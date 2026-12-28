import AdS5CFT4.SUSY.DefectLineLongODEBase
import AdS5CFT4.SUSY.DefectLineLongSign
/-! Second derivatives of the long defect block in the chosen convention. -/
noncomputable section
namespace AdS5CFT4.SUSY.DefectLine.SignAudit
open Blocks Filter
open scoped Topology ENNReal

def Hpp(x:ℂ):ℂ:=(slope (slope (gauss 3 4 8))).sum x
theorem fjet2{x:ℂ}(rx:‖x‖ₑ<1):
 HasDerivAt (deriv f) (-6*x*H x-6*x^2*Hp x-x^3*Hpp x) x:=by
 have R:‖x‖ₑ<(gauss 3 4 8).radius:=rx.trans_le Hrad
 have R':‖x‖ₑ<(slope (gauss 3 4 8)).radius:=R.trans_le (slope_radius _)
 have A:HasDerivAt H (Hp x) x:=slope_deriv _ R
 have B:HasDerivAt Hp (Hpp x) x:=slope_deriv _ R'
 have J:=(((((hasDerivAt_pow 2 x).const_mul (-3)).mul A)).sub (((hasDerivAt_pow 3 x)).mul B))
 have near:∀ᶠ y:ℂ in 𝓝 x,‖y‖ₑ<1:=(isOpen_lt continuous_enorm continuous_const).mem_nhds rx
 have E:deriv f=ᶠ[𝓝 x] fun t=> -3*t^2*H t-t^3*Hp t:=near.mono fun t ht=>(fjet ht).deriv
 apply (J.congr_of_eventuallyEq E).congr_deriv
 simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.mul_apply]
 ring
theorem actual_long2_Casimir{x:ℂ}(rx:‖x‖ₑ<1):
 reducedODE f x=10*f x:=by
 rw [reducedODE,(fjet rx).deriv,(fjet2 rx).deriv]
 have E:=gauss_ode 3 4 8 (regN 8 (by decide)) rx
 change x*(1-x)*Hpp x+(8-(3+4+1)*x)*Hp x-3*4*H x=0 at E
 unfold f
 linear_combination (-x^4)*E

#print axioms fjet2
#print axioms actual_long2_Casimir
end AdS5CFT4.SUSY.DefectLine.SignAudit
