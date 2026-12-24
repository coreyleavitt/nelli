# The cpp backend cannot build setjmp exceptions. Windows runs its fiber, a
# separate mechanism, and is not what this suite pins.
if getCommand() != "cpp" and not defined(windows):
  switch("exceptions", "setjmp")
