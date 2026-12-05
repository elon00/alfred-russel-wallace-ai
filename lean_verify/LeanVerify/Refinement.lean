import LeanVerify.Correctness
namespace LeanVerify
def alfred_russel_wallace_aiInitReserve : ReserveState :=
  { initialized := true, authority := 7, totalSupply := 0, reserveLamports := 500 }
example : (alfred_russel_wallace_aiDisburse alfred_russel_wallace_aiInitReserve 7 200).isSome = true := by decide
example : alfred_russel_wallace_aiDisburse alfred_russel_wallace_aiInitReserve 9 200 = none := by decide
example : alfred_russel_wallace_aiDisburse alfred_russel_wallace_aiInitReserve 7 600 = none := by decide
end LeanVerify
