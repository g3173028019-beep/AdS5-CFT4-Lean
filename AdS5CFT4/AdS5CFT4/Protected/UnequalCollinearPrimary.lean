import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.UnequalCollinear
open scoped InnerProductSpace
def up(d:ℝ)(k:ℕ):ℝ:=((k:ℝ)+1)*(d+k)
def w(d:ℝ):ℕ→ℝ
|0=>1
|k+1=>up d k*w d k
lemma up_pos{d:ℝ}(h:0<d)(k:ℕ):0<up d k:=by unfold up;positivity
lemma wpos{d:ℝ}(h:0<d)(k:ℕ):0<w d k:=by
 induction k with
 |zero=>simp [w]
 |succ k ih=>exact mul_pos (up_pos h k) ih
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
/-- Actual physical collinear generators, rescaled so H0=Δ/2 on a
scalar primary. Conformal algebra and Hilbert adjoints are inputs. -/
structure Rep(V:Type*)[NormedAddCommGroup V][InnerProductSpace ℂ V] where
 P : V→ₗ[ℂ]V
 K : V→ₗ[ℂ]V
 L : V→ₗ[ℂ]V
 kp:∀v,K (P v)-P (K v)=(2:ℂ)•L v
 lp:∀v,L (P v)-P (L v)=P v
 adjP:∀u v,inner ℂ (P u) v=inner ℂ u (K v)
 adjL:∀u v,inner ℂ (L u) v=inner ℂ u (L v)
def raised(R:Rep V)(v:V):ℕ→V
|0=>v
|k+1=>R.P (raised R v k)
theorem actual_weight(R:Rep V)(v:V)(d:ℝ)(L0:R.L v=((d/2:ℝ):ℂ)•v)(k:ℕ):
 R.L (raised R v k)=((d/2+k:ℝ):ℂ)•raised R v k:=by
 induction k with
 |zero=>simpa [raised] using L0
 |succ k ih=>
  change R.L (R.P (raised R v k))=_
  calc _=R.P (raised R v k)+R.P (R.L (raised R v k)):=(sub_eq_iff_eq_add.mp (R.lp _))
   _=(1:ℂ)•raised R v (k+1)+((d/2+k:ℝ):ℂ)•raised R v (k+1):=by rw [ih,map_smul];simp [raised]
   _=_:=by rw [←add_smul];congr 1;push_cast;ring
theorem actual_lower(R:Rep V)(v:V)(d:ℝ)(K0:R.K v=0)(L0:R.L v=((d/2:ℝ):ℂ)•v)(k:ℕ):
 R.K (raised R v (k+1))=(up d k:ℂ)•raised R v k:=by
 induction k with
 |zero=>
  change R.K (R.P v)=_
  rw [sub_eq_iff_eq_add.mp (R.kp v),K0,map_zero,add_zero,L0,smul_smul]
  simp only [raised];congr 1;unfold up;push_cast;ring
 |succ k ih=>
  change R.K (R.P (raised R v (k+1)))=_
  calc _=(2:ℂ)•R.L (raised R v (k+1))+R.P (R.K (raised R v (k+1))):=(sub_eq_iff_eq_add.mp (R.kp _))
   _=(2*((d/2+(k+1:ℕ):ℝ):ℂ))•raised R v (k+1)+(up d k:ℂ)•raised R v (k+1):=by
    rw [actual_weight R v d L0 (k+1),ih,smul_smul,map_smul] <;>rfl
   _=_:=by rw [←add_smul];congr 1;unfold up;push_cast;ring
theorem actual_norm(R:Rep V)(v:V)(d:ℝ)(K0:R.K v=0)(L0:R.L v=((d/2:ℝ):ℂ)•v)(k:ℕ):
 ‖raised R v k‖^2=w d k*‖v‖^2:=by
 induction k with
 |zero=>simp [raised,w]
 |succ k ih=>
  have A:=R.adjP (raised R v k) (raised R v (k+1))
  change inner ℂ (raised R v (k+1)) (raised R v (k+1))=inner ℂ (raised R v k) (R.K (raised R v (k+1))) at A
  rw [actual_lower R v d K0 L0,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at A
  have B:=congrArg Complex.re A
  have E:‖raised R v (k+1)‖^2=up d k*‖raised R v k‖^2:=by simpa [←Complex.ofReal_pow,Complex.mul_re] using B
  rw [E,ih,w];ring
theorem actual_orthogonal(R:Rep V)(v:V)(d:ℝ)(L0:R.L v=((d/2:ℝ):ℂ)•v)(i j:ℕ)(h:i≠j):
 inner ℂ (raised R v i) (raised R v j)=0:=by
 have A:=R.adjL (raised R v i) (raised R v j)
 rw [actual_weight R v d L0 i,actual_weight R v d L0 j,inner_smul_left,inner_smul_right] at A
 simp only [Complex.star_def,Complex.conj_ofReal] at A
 push_cast at A
 have B:((i:ℂ)-(j:ℂ))*inner ℂ (raised R v i) (raised R v j)=0:=by linear_combination A
 exact (mul_eq_zero.mp B).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))
def pc(d e:ℝ)(k r:ℕ):ℝ:=(-1:ℝ)^k/(w d k*w e r)
/-- Actual K_A+K_B adjacent contributions to the daughter at levels k,r. -/
theorem primary_row{d e:ℝ}(hd:0<d)(he:0<e)(k r:ℕ):
 pc d e (k+1) r*up d k+pc d e k (r+1)*up e r=0:=by
 simp only [pc,w,pow_succ]
 field_simp [(wpos hd k).ne',(wpos he r).ne',(up_pos hd k).ne',(up_pos he r).ne'] <;>ring
theorem primary_weight{d e:ℝ}(hd:0<d)(he:0<e)(k r:ℕ):
 (pc d e k r)^2*w d k*w e r=1/(w d k*w e r):=by
 have A:((-1:ℝ)^k)^2=1:=by rw [←pow_mul,mul_comm k 2,pow_mul];norm_num
 rw [pc,div_pow,A];field_simp [(wpos hd k).ne',(wpos he r).ne'] <;>ring
#print axioms actual_lower
#print axioms actual_norm
#print axioms actual_orthogonal
#print axioms primary_row
#print axioms primary_weight
end AdS5CFT4.Protected.UnequalCollinear
