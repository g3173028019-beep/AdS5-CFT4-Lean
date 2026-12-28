import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.RomansOmittedSix
open Real
def coeff(L:ℝ):ℝ:= -3/(16*L^2)
def k4:ℝ:=4/sqrt 3
def k2:ℝ:=2/sqrt 3
-- Distler-Zamora hep-th/9911040v2 Eq2.3, exact two scalar potential.
def original(L x s:ℝ):ℝ:=coeff L*(8+cosh (k4*x)-cosh (4*s)+4*cosh (k2*x-2*s)+4*cosh (k2*x+2*s))
def V(L x s:ℝ):ℝ:=coeff L*(8+cosh (k4*x)-cosh (4*s)+8*cosh (k2*x)*cosh (2*s))
lemma actual_original(L x s:ℝ):original L x s=V L x s:=by unfold original V;rw [cosh_add,cosh_sub];ring
lemma cJet(k t:ℝ):HasDerivAt (fun x=>cosh (k*x)) (k*sinh (k*t)) t:=by
 apply (((hasDerivAt_id' t).const_mul k).cosh).congr_deriv;ring
lemma sJet(k t:ℝ):HasDerivAt (fun x=>sinh (k*x)) (k*cosh (k*t)) t:=by
 apply (((hasDerivAt_id' t).const_mul k).sinh).congr_deriv;ring
def dx(L s x:ℝ):ℝ:=coeff L*(k4*sinh (k4*x)+8*(k2*sinh (k2*x)*cosh (2*s)))
def ds(L x s:ℝ):ℝ:=coeff L*(-4*sinh (4*s)+(8*cosh (k2*x))*(2*sinh (2*s)))
lemma dxJet(L s x:ℝ):HasDerivAt (fun x=>V L x s) (dx L s x) x:=by
 have J:=(((((cJet k4 x).const_add 8).sub_const (cosh (4*s))).add (((cJet k2 x).mul_const (cosh (2*s))).const_mul 8)).const_mul (coeff L))
 have F : (fun y:ℝ => coeff L * ((fun t:ℝ => 8 + cosh (k4*t) - cosh (4*s)) + fun t:ℝ => 8*(cosh (k2*t)*cosh (2*s))) y) = (fun y:ℝ => V L y s) := by
  funext y; change coeff L*((8+cosh (k4*y)-cosh (4*s))+8*(cosh (k2*y)*cosh (2*s))) = V L y s
  unfold V; ring
 rw [F] at J
 exact J
lemma dsJet(L x s:ℝ):HasDerivAt (V L x) (ds L x s) s:=by
 have J:=(((((cJet 4 s).const_sub (8+cosh (k4*x))).add ((cJet 2 s).const_mul (8*cosh (k2*x))))).const_mul (coeff L))
 apply J.congr_deriv;unfold ds;ring
lemma c4{s:ℝ}(h:cosh (2*s)=2):cosh (4*s)=7:=by
 rw [show 4*s=2*(2*s) by ring,cosh_two_mul,sinh_sq,h];norm_num
lemma s4{s:ℝ}(h:cosh (2*s)=2):sinh (4*s)=4*sinh (2*s):=by
 rw [show 4*s=2*(2*s) by ring,sinh_two_mul,h];ring
lemma actual_stationary(L:ℝ){s:ℝ}(h:cosh (2*s)=2):
 original L 0 s= -27/(8*L^2) ∧ deriv (fun x=>original L x s) 0=0 ∧ deriv (original L 0) s=0:=by
 have A:(fun x=>original L x s)=(fun x=>V L x s):=funext fun x=>actual_original L x s
 have B:original L 0=V L 0:=funext fun s=>actual_original L 0 s
 rw [A,B,(dxJet L s 0).deriv,(dsJet L 0 s).deriv]
 constructor
 · unfold V coeff;norm_num [h,c4 h];ring
 constructor <;>norm_num [dx,ds,h,s4 h,coeff] <;>ring_nf <;>simp
lemma k4sq:k4^2=16/3:=by unfold k4;rw [div_pow,sq_sqrt (by norm_num:0≤(3:ℝ))];norm_num
lemma k2sq:k2^2=4/3:=by unfold k2;rw [div_pow,sq_sqrt (by norm_num:0≤(3:ℝ))];norm_num
/-- Canonical real χ is actual SO(3)-invariant direction within the
 omitted SU(3) symmetric complex 6, original kinetic 1/2(∂χ)^2 (2.2).
 This is the actual derivative of the scalar EOM force. -/
theorem actual_tachyon(L:ℝ){s:ℝ}(h:cosh (2*s)=2):HasDerivAt (deriv (fun x=>original L x s)) (-5/L^2) 0:=by
 have A:(fun x=>original L x s)=(fun x=>V L x s):=funext fun x=>actual_original L x s
 rw [A]
 have E:deriv (fun x=>V L x s)=dx L s:=by funext x;exact (dxJet L s x).deriv
 rw [E]
 apply (((((sJet k4 0).const_mul k4).add ((((sJet k2 0).const_mul k2).mul_const (cosh (2*s))).const_mul 8))).const_mul (coeff L)).congr_deriv
 calc _=coeff L*(k4^2+16*k2^2):=by simp [h];ring_nf <;>simp
      _=_:=by rw [k4sq,k2sq];unfold coeff;ring
lemma actual_singlet(L:ℝ){s:ℝ}(h:cosh (2*s)=2):HasDerivAt (deriv (original L 0)) (9/L^2) s:=by
 have B:original L 0=V L 0:=funext fun s=>actual_original L 0 s
 rw [B]
 have E:deriv (V L 0)=ds L 0:=by funext t;exact (dsJet L 0 t).deriv
 rw [E]
 apply ((((sJet 4 s).const_mul (-4)).add (((sJet 2 s).const_mul 2).const_mul (8*cosh (k2*0)))).const_mul (coeff L)).congr_deriv
 simp [c4 h,h,coeff];ring
lemma actual_mixed(L s:ℝ):HasDerivAt (fun s=>deriv (fun x=>original L x s) 0) 0 s:=by
 have E:(fun s=>deriv (fun x=>original L x s) 0)=fun _:ℝ=>0:=by
  funext t
  have A:(fun x=>original L x t)=(fun x=>V L x t):=funext fun x=>actual_original L x t
  rw [A,(dxJet L t 0).deriv];simp [dx]
 rw [E];exact hasDerivAt_const s (0:ℝ)
/-- Eq2.6d at y=ln(z/ell), constant vacuum scalar fields:
 6 y′²+2e^(−2y)V=0, i.e. actual input equation below. -/
theorem physical_BF {L ell z s:ℝ}(lp:0<L)(ep:0<ell)(zp:0<z)(hs:cosh (2*s)=2)
 (H:6/z^2+2*(ell/z)^2*original L 0 s=0):
 ell^2=8*L^2/9 ∧ (-5/L^2)*ell^2= -40/9 ∧ (-5/L^2)*ell^2< -4 ∧ (9/L^2)*ell^2=8:=by
 rw [(actual_stationary L hs).1] at H
 have E:ell^2=8*L^2/9:=by field_simp [lp.ne',zp.ne'] at H;linarith
 have C:(-5/L^2)*ell^2= -40/9:=by rw [E];field_simp [lp.ne'];ring
 refine ⟨E,C,by rw [C];norm_num,?_⟩
 rw [E];field_simp [lp.ne'] <;>ring
theorem no_real_scaling_dimension(D:ℝ):D*(D-4)≠(-40/9:ℝ):=by
 intro h;nlinarith [sq_nonneg (D-2)]
#print axioms actual_stationary
#print axioms actual_tachyon
#print axioms actual_singlet
#print axioms actual_mixed
#print axioms physical_BF
#print axioms no_real_scaling_dimension
end AdS5CFT4.Moduli.RomansOmittedSix
