import AdS5CFT4.SUSY.SchurAdS3CS
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Actual first variation of the shifted CS density and the boundary
metric term for the physical meromorphic polarization.
The boundary orientation is explicit: the current term is a wedge
pairing δAζ J_bar−δA_bar Jζ. The condition J_bar=0 selects s=+1,
regardless of the sign of k. Compare Bonetti--Rastelli (3.71)--(3.73). -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Matrix
lemma pair_scale_l {n:ℕ}(r:ℂ)(A B:Col n):pair (r • A) B=r*pair A B:=by
 simp [pair,smul_mul_assoc,smul_eq_mul]
lemma pair_scale_r {n:ℕ}(r:ℂ)(A B:Col n):pair A (r • B)=r*pair A B:=by
 simp [pair,mul_smul_comm,smul_eq_mul]
lemma cm_scale_l {n:ℕ}(r:ℂ)(A B:Col n):cm (r • A) B=r • cm A B:=by
 simp [cm,smul_mul_assoc,mul_smul_comm,smul_sub]
lemma cm_scale_r {n:ℕ}(r:ℂ)(A B:Col n):cm A (r • B)=r • cm A B:=by
 simp [cm,smul_mul_assoc,mul_smul_comm,smul_sub]
lemma scale_curl {n:ℕ}(r:ℂ)(D:Jet n)(i j:Fin 3):curl (r • D) i j=r • curl D i j:=by
 simp [curl,smul_sub]
lemma lin_scale_l {n:ℕ}(r:ℂ)(A:One n)(D:Jet n):
 linearCS (r • A) D=r*linearCS A D:=by
 simp [linearCS,cyc,pair_scale_l];ring
lemma lin_scale_r {n:ℕ}(r:ℂ)(A:One n)(D:Jet n):
 linearCS A (r • D)=r*linearCS A D:=by
 simp [linearCS,cyc,scale_curl,pair_scale_r];ring
lemma cubic_scale {n:ℕ}(r:ℂ)(A:One n):
 cubicCS (r • A)=r^3*cubicCS A:=by
 simp [cubicCS,alt,cm_scale_l,cm_scale_r,pair_scale_l,pair_scale_r];ring
lemma mix_scale1 {n:ℕ}(r:ℂ)(A E:One n):mix1 A (r • E)=r*mix1 A E:=by
 simp [mix1,cyc,alt,pair_scale_l];ring
lemma mix_scale2 {n:ℕ}(r:ℂ)(A E:One n):mix2 A (r • E)=r^2*mix2 A E:=by
 simp [mix2,cyc,alt,cm_scale_l,cm_scale_r,pair_scale_r];ring
theorem actual_polynomial {n:ℕ}(A E:One n)(DA DE:Jet n)(r:ℂ):
 CS (A+r • E) (DA+r • DE)=CS A DA+r^2*covPhi A E DE+r^3*cubicCS E+
    r*(2*BF E A DA+boundary A E DA DE):=by
 rw [physical_transgression,actual_cov,actual_cov,cubic_scale,actual_BF,actual_BF,
  actual_boundary,actual_boundary,lin_scale_l,lin_scale_r,lin_scale_l,lin_scale_r,mix_scale1,mix_scale2]
 ring
theorem actual_first_variation {n:ℕ}(A E:One n)(DA DE:Jet n):
 HasDerivAt (fun r:ℂ=>CS (A+r • E) (DA+r • DE)) (2*BF E A DA+boundary A E DA DE) 0:=by
 simp_rw [actual_polynomial]
 let B:=2*BF E A DA+boundary A E DA DE
 have P:=(((hasDerivAt_id (0:ℂ)).pow 2).mul_const (covPhi A E DE)).const_add (CS A DA)
 have Q:=((hasDerivAt_id (0:ℂ)).pow 3).mul_const (cubicCS E)
 have H:=((hasDerivAt_id (0:ℂ)).mul_const B)
 convert ((P.add Q).add H) using 1
 · rfl
 · simp [B]
/-- With ζ=x+iy and the Euclidean star in the oriented real x,y plane,
*dζ=−i dζ and *dbarζ=+i dbarζ. Actual components in dx,dy. -/
def star(v:Fin 2→ℂ):Fin 2→ℂ:=![-v 1,v 0]
theorem star_hol:star ![1,Complex.I]=(-Complex.I) • (![1,Complex.I]:Fin 2→ℂ):=by
  funext i;fin_cases i <;>simp [star,smul_eq_mul,Complex.I_mul_I]
theorem star_anti:star ![1,-Complex.I]=Complex.I • (![1,-Complex.I]:Fin 2→ℂ):=by
  funext i;fin_cases i <;>simp [star,smul_eq_mul,Complex.I_mul_I]
def bdyWedge {n:ℕ}(A E:Fin 2→Col n):ℂ:=pair (E 0) (A 1)-pair (E 1) (A 0)
def bdyMetric {n:ℕ}(k s:ℂ)(A:Fin 2→Col n):ℂ:=
 s*k/(8*(Real.pi:ℂ))*Complex.I*(pair (A 0) (A 1)+pair (A 1) (A 0))
theorem bdy_first_variation {n:ℕ}(k s:ℂ)(A E:Fin 2→Col n):
 HasDerivAt (fun r:ℂ=>bdyMetric k s (A+r • E))
   (Complex.I*k*s/(4*(Real.pi:ℂ))*(pair (E 0) (A 1)+pair (E 1) (A 0))) 0:=by
  let c:=s*k/(8*(Real.pi:ℂ))*Complex.I
  let L:=pair (E 0) (A 1)+pair (E 1) (A 0)
  let Q:=pair (E 0) (E 1)
  have e(r:ℂ):bdyMetric k s (A+r • E)=bdyMetric k s A+r*(2*c*L)+r^2*(2*c*Q):=by
    unfold bdyMetric L Q c
    simp only [Pi.add_apply,Pi.smul_apply,pair_l,pair_r,pair_scale_l,pair_scale_r,pair_swap];ring
  simp_rw [e]
  have P:=((hasDerivAt_id (0:ℂ)).mul_const (2*c*L)).const_add (bdyMetric k s A)
  have H:=((hasDerivAt_id (0:ℂ)).pow 2).mul_const (2*c*Q)
  convert P.add H using 1
  · rfl
  · simp [c,L] <;>ring <;>simp
def Janti {n:ℕ}(s:ℂ)(A:Fin 2→Col n):Col n:=((1-s)/2) • A 1
def Jhol {n:ℕ}(s:ℂ)(A:Fin 2→Col n):Col n:=((1+s)/2) • A 0
theorem actual_boundary_polarization {n:ℕ}(k s:ℂ)(A E:Fin 2→Col n):
 -Complex.I*k/(4*(Real.pi:ℂ))*bdyWedge A E+
 deriv (fun r:ℂ=>bdyMetric k s (A+r • E)) 0=
 -Complex.I*k/(2*(Real.pi:ℂ))*(pair (E 0) (Janti s A)-pair (E 1) (Jhol s A)):=by
 rw [(bdy_first_variation k s A E).deriv]
 unfold bdyWedge Janti Jhol;rw [pair_scale_r,pair_scale_r];ring
def antiCoefficient(k s:ℂ):ℂ:= -Complex.I*k/(4*(Real.pi:ℂ))*(1-s)
theorem unique_chiral {k s:ℂ}(K:k≠0):antiCoefficient k s=0 ↔ s=1:=by
 unfold antiCoefficient
 have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have W: -Complex.I*k/(4*(Real.pi:ℂ))≠0:=div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) K) (mul_ne_zero (by norm_num) P)
 constructor
 · intro H;exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left W)).symm
 · rintro rfl;ring
theorem selected_hol {n:ℕ}(A:Fin 2→Col n):Janti 1 A=0 ∧ Jhol 1 A=A 0:=by simp [Janti,Jhol]
#print axioms actual_first_variation
#print axioms star_hol
#print axioms actual_boundary_polarization
#print axioms unique_chiral
end AdS5CFT4.SUSY.SchurBulk
