import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Dymarsky–Gubser–Guralnik–Maldacena hep-th/0604058
Eqs.4.12–4.20, actual Euclidean AdS5×S5 Cartesian transverse
coordinates (X^μ,Y^m,U^i). The closed two-form ω=dX^μ∧dY^μ
has the comass bound in the literal background metric. Use the
orientation for which ∂₁X=A⁻¹∂₂Y, where A=(|Y|²+|U|²)/R².
No global pseudo-holomorphic surface existence or arbitrary-loop
regularized area is claimed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.ZaremboCalibration
abbrev X4:=Fin 4→ℝ
abbrev U2:=Fin 2→ℝ
abbrev W:=X4×X4×U2
def dot{ι:Type*}[Fintype ι](x y:ι→ℝ):ℝ:=∑i,x i*y i
lemma dot_comm{ι:Type*}[Fintype ι](x y:ι→ℝ):dot x y=dot y x:=by simp [dot,mul_comm]
lemma dot_add{ι:Type*}[Fintype ι](x y z:ι→ℝ):dot (x+y) z=dot x z+dot y z:=by
 simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma dot_sub{ι:Type*}[Fintype ι](x y z:ι→ℝ):dot (x-y) z=dot x z-dot y z:=by
 simp [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul{ι:Type*}[Fintype ι](c:ℝ)(x y:ι→ℝ):dot (c • x) y=c*dot x y:=by
 simp [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma dot_sub_right{ι:Type*}[Fintype ι](x y z:ι→ℝ):dot x (y-z)=dot x y-dot x z:=by
 rw [dot_comm x, dot_sub,dot_comm y x,dot_comm z x]
lemma dot_smul_right{ι:Type*}[Fintype ι](c:ℝ)(x y:ι→ℝ):dot x (c • y)=c*dot x y:=by
 rw [dot_comm x,dot_smul,dot_comm y x]
lemma dot_nonneg{ι:Type*}[Fintype ι](x:ι→ℝ):0≤dot x x:=Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
lemma dot_zero{ι:Type*}[Fintype ι](x:ι→ℝ):dot x x=0↔x=0:=by
 constructor
 · intro h
   have H:∀i∈(Finset.univ:Finset ι),x i*x i=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈(Finset.univ:Finset ι))=>mul_self_nonneg (x i))).mp h
   funext i
   exact (mul_self_eq_zero.mp (H i (Finset.mem_univ i)))
 · rintro rfl;simp [dot]

/-- Literal source metric coefficient, at a regular bulk point. -/
def warp(R:ℝ)(p:W):ℝ:=(dot p.2.1 p.2.1+dot p.2.2 p.2.2)/R^2
def metric(A:ℝ)(v w:W):ℝ:=A*dot v.1 w.1+A⁻¹*(dot v.2.1 w.2.1+dot v.2.2 w.2.2)
def J(A:ℝ)(v:W):W:=(A⁻¹ • v.2.1,(-A) • v.1,0)
def omega(v w:W):ℝ:=dot v.1 w.2.1-dot v.2.1 w.1
lemma metric_comm(A:ℝ)(v w:W):metric A v w=metric A w v:=by
 simp [metric,dot_comm]
lemma metric_sub(A:ℝ)(v w z:W):metric A (v-w) z=metric A v z-metric A w z:=by
 simp only [metric,Prod.fst_sub,Prod.snd_sub,dot_sub]
 ring
lemma metric_sub_right(A:ℝ)(v w z:W):metric A v (w-z)=metric A v w-metric A v z:=by
 rw [metric_comm A v,metric_sub,metric_comm A w v,metric_comm A z v]
lemma warp_pos(R:ℝ)(p:W)(hR:R≠0)(hr:0<dot p.2.1 p.2.1+dot p.2.2 p.2.2):0<warp R p:=
 div_pos hr (sq_pos_of_ne_zero hR)
lemma metric_nonneg{A:ℝ}(ha:0<A)(v:W):0≤metric A v v:=by
 unfold metric
 exact add_nonneg (mul_nonneg ha.le (dot_nonneg v.1)) (mul_nonneg (inv_nonneg.mpr ha.le) (add_nonneg (dot_nonneg v.2.1) (dot_nonneg v.2.2)))
lemma metric_zero{A:ℝ}(ha:0<A)(v:W):metric A v v=0↔v=0:=by
 constructor
 · intro h
   have X:=dot_nonneg v.1
   have Y:=dot_nonneg v.2.1
   have U:=dot_nonneg v.2.2
   have A':0<A⁻¹:=inv_pos.mpr ha
   have hxprod:A*dot v.1 v.1=0:=by
    unfold metric at h
    linarith [mul_nonneg ha.le X,mul_nonneg A'.le (add_nonneg Y U)]
   have hX:dot v.1 v.1=0:=(mul_eq_zero.mp hxprod).resolve_left ha.ne'
   have hYU:dot v.2.1 v.2.1+dot v.2.2 v.2.2=0:=by
    unfold metric at h
    rw [hX,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt A')
   have hY:dot v.2.1 v.2.1=0:=by linarith
   have hU:dot v.2.2 v.2.2=0:=by linarith
   rcases v with ⟨x,y,u⟩
   exact Prod.ext ((dot_zero x).mp hX) (Prod.ext ((dot_zero y).mp hY) ((dot_zero u).mp hU))
 · rintro rfl;simp [metric,dot]
lemma J_square{A:ℝ}(ha:A≠0)(v:W):J A (J A v)=(-v.1,-v.2.1,0):=by
 apply Prod.ext
 · change A⁻¹ • ((-A) • v.1)= -v.1
   rw [smul_smul, mul_neg, inv_mul_cancel₀ ha,neg_one_smul]
 · apply Prod.ext
   · change (-A) • (A⁻¹ • v.2.1)= -v.2.1
     rw [smul_smul,neg_mul,mul_inv_cancel₀ ha,neg_one_smul]
   · rfl
lemma calibrating_form{A:ℝ}(ha:A≠0)(v w:W):
 metric A v (J A w)=omega v w:=by
 simp only [metric,J,omega,dot_smul_right]
 have H:dot v.2.2 (0:U2)=0:=by simp [dot]
 rw [H,add_zero]
 field_simp [ha]
 <;>ring
lemma J_metric{A:ℝ}(ha:A≠0)(v w:W):
 metric A (J A v) (J A w)=metric A v w-A⁻¹*dot v.2.2 w.2.2:=by
 simp only [J,metric,dot_smul,dot_smul_right]
 have H:dot (0:U2) 0=0:=by simp [dot]
 rw [H,add_zero]
 field_simp [ha]
 <;>ring

def gramDet(A:ℝ)(v w:W):ℝ:=metric A v v*metric A w w-(metric A v w)^2
def ng(A:ℝ)(v w:W):ℝ:=Real.sqrt (gramDet A v w)
lemma conformal_area{A:ℝ}(ha:0<A)(v w:W)
 (hc:metric A v v=metric A w w)(ho:metric A v w=0):ng A v w=metric A v v:=by
 unfold ng gramDet
 rw [←hc,ho,zero_pow (by decide),sub_zero,show metric A v v*metric A v v=(metric A v v)^2 by ring]
 exact Real.sqrt_sq (metric_nonneg ha v)

theorem local_square{A:ℝ}(ha:0<A)(v w:W)
 (hc:metric A v v=metric A w w)(ho:metric A v w=0):
 ng A v w-omega v w=
 (metric A (v-J A w) (v-J A w)+A⁻¹*dot w.2.2 w.2.2)/2:=by
 rw [conformal_area ha v w hc ho,metric_sub,metric_sub_right,metric_sub_right,
  metric_comm A (J A w) v,calibrating_form ha.ne',J_metric ha.ne',←hc]
 ring
theorem true_bound{A:ℝ}(ha:0<A)(v w:W)
 (hc:metric A v v=metric A w w)(ho:metric A v w=0):omega v w≤ng A v w:=by
 rw [←sub_nonneg,local_square ha v w hc ho]
 have E:=metric_nonneg ha (v-J A w)
 have F:=dot_nonneg w.2.2
 positivity
theorem saturation{A:ℝ}(ha:0<A)(v w:W)
 (hc:metric A v v=metric A w w)(ho:metric A v w=0):
 ng A v w=omega v w↔v=J A w ∧ w.2.2=0:=by
 constructor
 · intro h
   have E:=local_square ha v w hc ho
   rw [h,sub_self] at E
   have a0:=metric_nonneg ha (v-J A w)
   have b0:=dot_nonneg w.2.2
   have c0:0<A⁻¹:=inv_pos.mpr ha
   have a1:metric A (v-J A w) (v-J A w)=0:=by
    linarith [mul_nonneg c0.le b0]
   have b1:A⁻¹*dot w.2.2 w.2.2=0:=by linarith
   have b2:dot w.2.2 w.2.2=0:=(mul_eq_zero.mp b1).resolve_left c0.ne'
   exact ⟨sub_eq_zero.mp ((metric_zero ha _).mp a1),(dot_zero _).mp b2⟩
 · rintro ⟨h,hu⟩
   have E:=local_square ha v w hc ho
   have F:metric A (v-J A w) (v-J A w)+A⁻¹*dot w.2.2 w.2.2=0:=by simp [h,hu,metric,dot]
   rw [F,zero_div] at E
   exact sub_eq_zero.mp E
#print axioms J_square
#print axioms calibrating_form
#print axioms local_square
#print axioms saturation
end AdS5CFT4.SUSY.ZaremboCalibration
