import AdS5CFT4.SUSY.FiniteAngleEnergyFlow

/-! # Energy, momentum and the Born endpoint measures
A calorimetric source in its center-of-mass frame is a finite list of
massless outgoing energies and spatial unit directions. Ordered pairs
include self-correlations. The 1/2 is dcosχ=−2dz. Both Ward moments
are proved before specialising to the two massless Born particles. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.SUSY.Calorimeter
abbrev Dir:=Fin 3→ℝ
def dot (v w:Dir):=∑a,v a*w a
def angle (v w:Dir):=(1-dot v w)/2
def test {ι:Type*}[Fintype ι](e:ι→ℝ)(v:ι→Dir)(Q:ℝ)(g:ℝ→ℝ):=
    (∑i,∑j,e i*e j*g (angle (v i) (v j)))/(2*Q^2)

theorem support (v w:Dir)(p:dot v v=1)(q:dot w w=1):0≤angle v w ∧ angle v w≤1:=by
  have H₁:0≤∑a,(v a-w a)^2:=sum_nonneg fun _ _↦sq_nonneg _
  have H₂:0≤∑a,(v a+w a)^2:=sum_nonneg fun _ _↦sq_nonneg _
  have A:∑a,(v a-w a)^2=dot v v+dot w w-2*dot v w:=by unfold dot;rw [←sum_add_distrib,mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro a _;ring
  have B:∑a,(v a+w a)^2=dot v v+dot w w+2*dot v w:=by unfold dot;rw [←sum_add_distrib,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro a _;ring
  unfold angle;constructor <;>linarith

theorem energy {ι:Type*}[Fintype ι](e:ι→ℝ)(v:ι→Dir){Q:ℝ}(n:Q≠0)(h:∑i,e i=Q):
    test e v Q (fun _↦1)=1/2:=by
  unfold test;simp only [mul_one,←mul_sum,←sum_mul,h];field_simp [n] <;>ring

theorem momentum {ι:Type*}[Fintype ι](e:ι→ℝ)(v:ι→Dir){Q:ℝ}(n:Q≠0)(h:∑i,e i=Q)
    (rest:∀a,∑i,e i*v i a=0):test e v Q id=1/4:=by
  have E (i:ι):∑j,e j*dot (v i) (v j)=0:=by
    unfold dot;simp_rw [mul_sum];rw [sum_comm];apply sum_eq_zero;intro a _
    simp_rw [show ∀j,e j*(v i a*v j a)=v i a*(e j*v j a) from fun j↦by ring,←mul_sum,rest,mul_zero]
  have A (i:ι):∑j,e i*e j*angle (v i) (v j)=e i*Q/2:=by
    have K(j:ι):e i*e j*angle (v i) (v j)=e i/2*e j-e i/2*(e j*dot (v i) (v j)):=by unfold angle;ring
    simp_rw [K];rw [sum_sub_distrib,←mul_sum,←mul_sum,h,E];ring
  unfold test;simp only [id_eq,A,←sum_div,←sum_mul,h];field_simp [n] <;>ring

theorem born (g:ℝ→ℝ)(v:Dir)(u:dot v v=1){Q:ℝ}(q:Q≠0):
    test (fun _:Fin 2↦Q/2) (![v,-v]:Fin 2→Dir) Q g=(g 0+g 1)/4:=by
  have N:dot v (-v)= -1:=by rw [←u];simp [dot,sum_neg_distrib]
  have M:dot (-v) v= -1:=by simpa [dot,sum_neg_distrib] using N
  have S:dot (-v) (-v)=1:=by simpa [dot] using u
  norm_num [test,angle,Fin.sum_univ_succ,u,N,M,S];field_simp [q] <;>ring

#print axioms energy
#print axioms momentum
#print axioms born
end AdS5CFT4.SUSY.Calorimeter
