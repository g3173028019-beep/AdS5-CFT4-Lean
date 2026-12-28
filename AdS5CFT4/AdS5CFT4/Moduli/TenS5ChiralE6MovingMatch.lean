import AdS5CFT4.Moduli.TenS5ChiralE6Kinetic
import AdS5CFT4.Moduli.TenS5ChiralE6Potential
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open ChiralStaticAmbient (dynMass sI sJ movingMass)
open scoped Matrix BigOperators
def omega(s:Vec):ℝ:=s 0+s 1+s 2
def originalEff(d s p:Vec)(χ:ℝ):ℝ:=originalV d χ-originalK d s p χ 0
/-- Exact physical canonical chiral momentum with original BHS
Eq4.11 scalar derivative, not an assumed kinetic normalization. -/
theorem actual_chiral_momentum(d s p:Vec)(tp:∀i,0<d i)(χ b:ℝ)(hs:∑i:Axis,s i=0):HasDerivAt (fun q=>originalK d s p χ q) (-b) b:=by
 have E:(fun q=>originalK d s p χ q)=(fun q:ℝ=> -(∑i:Axis,(s i)^2)-(q^2+(omega s)^2*(sinh χ)^2)/2):=by funext q;rw [actual_original_K d s p tp χ q hs];rfl
 rw [E]
 apply ((hasDerivAt_const b (-(∑i:Axis,(s i)^2))).fun_sub ((((hasDerivAt_id' b).fun_pow 2).add_const ((omega s)^2*(sinh χ)^2)).div_const 2)).congr_deriv
 ring
lemma actual_eff_read(d s p:Vec)(tp:∀i,0<d i)(χ:ℝ)(hs:∑i:Axis,s i=0):originalEff d s p χ=dynMass (tD d) (Equiv.refl Axis)*cosh χ-sI (tD d) (Equiv.refl Axis)*sJ (tD d) (Equiv.refl Axis)+(∑i:Axis,(s i)^2)+(omega s)^2*(sinh χ)^2/2:=by
 unfold originalEff omega;rw [actual_original_V d tp,actual_original_K d s p tp χ 0 hs];ring
/-- Exact original reduced V−K for a fixed spacelike SL6 derivative.
Finite χ force is independent 27 coset derivative; χ quadratic
Hessian includes motion even though original potential contains none. -/
theorem actual_eff_force(d s p:Vec)(tp:∀i,0<d i)(χ:ℝ)(hs:∑i:Axis,s i=0):HasDerivAt (originalEff d s p) (dynMass (tD d) (Equiv.refl Axis)*sinh χ+(omega s)^2*sinh χ*cosh χ) χ:=by
 let A:=dynMass (tD d) (Equiv.refl Axis)
 let B:=sI (tD d) (Equiv.refl Axis)*sJ (tD d) (Equiv.refl Axis)
 let N:ℝ:=∑i:Axis,(s i)^2
 let w:=omega s
 have E:originalEff d s p=(fun x=>A*cosh x-B+N+(w^2/2)*(sinh x)^2):=by funext x;rw [actual_eff_read d s p tp x hs];change A*cosh x-B+N+w^2*(sinh x)^2/2=_;ring
 rw [E]
 apply (((((hasDerivAt_cosh χ).const_mul A).sub_const B).add_const N).fun_add (((hasDerivAt_sinh χ).fun_pow 2).const_mul (w^2/2))).congr_deriv
 change _=A*sinh χ+w^2*sinh χ*cosh χ;ring
/-- Independent original 5d physical moving mass Hessian. -/
theorem actual_E6_moving_hessian(d s p:Vec)(tp:∀i,0<d i)(hs:∑i:Axis,s i=0):deriv (fun x=>deriv (originalEff d s p) x) 0=movingMass (tD d) s (Equiv.refl Axis):=by
 have E:(fun x=>deriv (originalEff d s p) x)=(fun x=>dynMass (tD d) (Equiv.refl Axis)*sinh x+(omega s)^2*sinh x*cosh x):=funext (fun x=>(actual_eff_force d s p tp x hs).deriv)
 rw [E]
 have H:=((hasDerivAt_sinh (0:ℝ)).const_mul (dynMass (tD d) (Equiv.refl Axis))).fun_add (((hasDerivAt_sinh (0:ℝ)).const_mul ((omega s)^2)).fun_mul (hasDerivAt_cosh (0:ℝ)))
 rw [H.deriv];simp [movingMass,omega,sI]
def permEff(d s p:Vec)(e:Equiv.Perm Axis)(χ:ℝ):ℝ:=originalEff (fun i=>d (e i)) (fun i=>s (e i)) (fun i=>p (e i)) χ
/-- All oriented complementary triple channels, literal finite
relabeling; standard SO6 orientation covariance of the physical mode. -/
theorem actual_E6_all_moving_hessian(d s p:Vec)(tp:∀i,0<d i)(hs:∑i:Axis,s i=0)(e:Equiv.Perm Axis):deriv (fun x=>deriv (permEff d s p e) x) 0=movingMass (tD d) s e:=by
 have S:∑i:Axis,s (e i)=0:=by rw [Equiv.sum_comp e s,hs]
 unfold permEff
 rw [actual_E6_moving_hessian (fun i=>d (e i)) (fun i=>s (e i)) (fun i=>p (e i)) (fun i=>tp (e i)) S]
 change dynMass (fun i=>tD d (e i)) (Equiv.refl Axis)+(s (e 0)+s (e 1)+s (e 2))^2=movingMass (tD d) s e
 rw [←actual_dynMass_permute];rfl
#print axioms actual_chiral_momentum
#print axioms actual_eff_force
#print axioms actual_E6_moving_hessian
#print axioms actual_E6_all_moving_hessian
end AdS5CFT4.Moduli.ChiralE6
