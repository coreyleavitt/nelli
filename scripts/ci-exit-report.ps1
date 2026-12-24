<#
.SYNOPSIS
  Helpers for the Windows walker steps: say WHY a test process failed.

.DESCRIPTION
  Dot-source this file. A bare "exit code 1" cannot tell `quit(1)` from a
  Windows OS exception (stack overflow, access violation, heap corruption);
  these helpers keep the real code and name it.

    Invoke-WithTail      runs a script block, streams its output live, and
                         returns @{ Code; Tail } (the last N output lines).
    Format-ExitCode      "<decimal> (0x<hex8>) <NTSTATUS name>".
    Write-TestFailure    prints the code, the name and the output tail.
#>

function Get-NtStatusName {
  param([int]$Code)
  switch ([uint32]([BitConverter]::ToUInt32([BitConverter]::GetBytes($Code), 0))) {
    0xC00000FD { 'STATUS_STACK_OVERFLOW (stack overflow)' }
    0xC0000005 { 'STATUS_ACCESS_VIOLATION (access violation)' }
    0xC0000409 { 'STATUS_STACK_BUFFER_OVERRUN (stack buffer overrun / fail-fast)' }
    0xC0000374 { 'STATUS_HEAP_CORRUPTION (heap corruption)' }
    0xC000001D { 'STATUS_ILLEGAL_INSTRUCTION' }
    0xC0000094 { 'STATUS_INTEGER_DIVIDE_BY_ZERO' }
    0xC0000142 { 'STATUS_DLL_INIT_FAILED' }
    0xC0000135 { 'STATUS_DLL_NOT_FOUND' }
    0xC000013A { 'STATUS_CONTROL_C_EXIT' }
    default    { '' }
  }
}

function Format-ExitCode {
  param([int]$Code)
  $name = Get-NtStatusName $Code
  $s = '{0} (0x{1:X8})' -f $Code, $Code
  if ($name) { $s += " $name" }
  elseif ($Code -lt 0) { $s += ' (negative: a Windows OS exception, not quit(n))' }
  $s
}

function Invoke-WithTail {
  param(
    [Parameter(Mandatory = $true)][scriptblock]$Command,
    [int]$Lines = 40
  )
  $ring = [System.Collections.Generic.Queue[string]]::new()
  $prev = $ErrorActionPreference
  # Native stderr merged with 2>&1 must not become a terminating error.
  $ErrorActionPreference = 'Continue'
  $global:LASTEXITCODE = 0
  try {
    & $Command 2>&1 | ForEach-Object {
      $s = "$_"
      Write-Host $s
      $ring.Enqueue($s)
      while ($ring.Count -gt $Lines) { [void]$ring.Dequeue() }
    }
    $code = [int]$global:LASTEXITCODE
  } finally {
    $ErrorActionPreference = $prev
  }
  [pscustomobject]@{ Code = $code; Tail = @($ring) }
}

function Write-TestFailure {
  param(
    [Parameter(Mandatory = $true)][string]$Name,
    [Parameter(Mandatory = $true)][int]$Code,
    [string[]]$Tail = @(),
    [string]$Phase = 'run'
  )
  Write-Host "!! $Name FAILED ($Phase): exit code $(Format-ExitCode $Code)"
  Write-Host "--- last $($Tail.Count) output lines of $Name ---"
  foreach ($l in $Tail) { Write-Host $l }
  Write-Host "--- end of $Name ---"
}
