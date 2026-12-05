import LeanVerify.Invariants
namespace LeanVerify
theorem alfred_russel_wallace_ai_curve_price_nonzero (supply : Nat) :
    alfred_russel_wallace_aiCurvePrice supply > 0 := by
  unfold alfred_russel_wallace_aiCurvePrice alfred_russel_wallace_aiInitialPrice
  omega

theorem alfred_russel_wallace_ai_unauthorized_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hAuth : caller != st.authority) : alfred_russel_wallace_aiDisburse st caller amt = none := by
  simp [alfred_russel_wallace_aiDisburse, hAuth]

theorem alfred_russel_wallace_ai_over_reserve_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hOver : amt > st.reserveLamports) : alfred_russel_wallace_aiDisburse st caller amt = none := by
  unfold alfred_russel_wallace_aiDisburse
  have hCmp : decide (amt > st.reserveLamports) = true := decide_eq_true hOver
  rw [hCmp]
  simp
end LeanVerify
