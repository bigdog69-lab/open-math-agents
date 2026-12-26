import Nut8.Check
/- Two controls. Reject a zero witness and a missing stream. -/
namespace EightOrbits.Tests
open EightOrbits.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096

theorem zero_rejected : scan 9 4 5 844818125974974910879914011794379129156137294670407386 54783 2 0x180c0603017fc0a04fe80c0601027fc0a02fe80c0605007fc0a02fe80c06030180bfa00fe7fbfdfeff80bfa01027fbfdfd007fc0a030280c06010280bf9fefe804020100804020100 = 0 := by decide +kernel
theorem truncated_rejected : scan 9 4 5 844818125974974910879914011794379129156137294670407386 54783 2 0 = 0 := by decide +kernel

end EightOrbits.Tests
