import AdS5CFT4.Protected.GiantHHLColorMeasured
import AdS5CFT4.Protected.GiantHHLHigherProbe
/-! Normalize by the *actual* finite-rank Gaussian two-point function
of each external field. Adjacent outgoing Schur phase is displayed
explicitly: the raw determinant convention gives the negative cubic
component. The classical phase of the heavy wavefunction can reverse it.
No light norm is set equal to a planar coefficient at finite rank. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Exterior Real
open AdS5CFT4.Protected.TraceSplit (tr)
def lightNorm(N L:ℕ):ℝ:=(Gaussian.inner (tr N L) (tr N L)).re
def heavyNorm(N J:ℕ):ℝ:=(Gaussian.inner (column N J) (column N J)).re
def measured3(N J:ℕ):ℝ:=
 -(Gaussian.inner (cubicWord (column N J)) (column N (J+1))).re/
 sqrt (heavyNorm N J*heavyNorm N (J+1)*lightNorm N 3)
def measured4(N J:ℕ):ℝ:=
 (Gaussian.inner (quarticWord (column N (J+1))) (column N (J+1))).re/
 sqrt (heavyNorm N (J+1)*heavyNorm N (J+1)*lightNorm N 4)
lemma heavy_step(N J:ℕ):heavyNorm N (J+1)=((N-J:ℕ):ℝ)*heavyNorm N J:=by
 have e:=congrArg Complex.re (fNorm_step N J)
 simp only [heavyNorm,column_norm,fNorm,Complex.natCast_re,Complex.mul_re,Complex.natCast_im,zero_mul,sub_zero] at e ⊢
 exact e
lemma heavy_pos{N J:ℕ}(h:J≤N):0<heavyNorm N J:=by
 unfold heavyNorm;exact Gaussian.self_pos _ (fun e=>by have H: N<J:=(column_exclusion N J).mp e;omega)
theorem normalized3 {N J:ℕ}(h:J<N)(hl:0<lightNorm N 3):
 measured3 N J=3*(J:ℝ)*sqrt ((N-J:ℕ):ℝ)/sqrt (lightNorm N 3):=by
 have hp:=heavy_pos (J:=J) (N:=N) h.le
 have hq:=heavy_pos (J:=J+1) (N:=N) (by omega)
 have hdiff:0<((N-J:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt h
 unfold measured3
 rw [three_color]
 have r:(-(3:ℂ)*(J:ℂ)*fNorm N (J+1)).re= -3*(J:ℝ)*heavyNorm N (J+1):=by
  unfold fNorm heavyNorm;rw [column_norm];simp [Complex.mul_re] <;>ring
 rw [r,show -(-3*(J:ℝ)*heavyNorm N (J+1))=3*(J:ℝ)*heavyNorm N (J+1) by ring,heavy_step,sqrt_mul (by positivity:0≤heavyNorm N J*(((N-J:ℕ):ℝ)*heavyNorm N J)),show heavyNorm N J*(((N-J:ℕ):ℝ)*heavyNorm N J)=heavyNorm N J^2*((N-J:ℕ):ℝ) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
 field_simp [hp.ne',(sqrt_pos.mpr hl).ne',(sqrt_pos.mpr hdiff).ne']
 rw [sq_sqrt hdiff.le]
theorem normalized4 {N J:ℕ}(h:J+1≤N)(hl:0<lightNorm N 4):
 measured4 N J=(4*(J:ℝ)*((N-J:ℕ):ℝ)-2*((J:ℝ)+1)*J)/sqrt (lightNorm N 4):=by
 have hp:=heavy_pos h
 unfold measured4
 rw [four_color]
 have q:((4*(J:ℂ)*((N-J:ℕ):ℂ)-2*((J:ℂ)+1)*(J:ℂ))*fNorm N (J+1)).re=
   (4*(J:ℝ)*((N-J:ℕ):ℝ)-2*((J:ℝ)+1)*J)*heavyNorm N (J+1):=by
  unfold fNorm heavyNorm;rw [column_norm];simp [Complex.mul_re,Complex.sub_re,Complex.add_re] <;>ring
 rw [q,sqrt_mul (mul_nonneg hp.le hp.le),←pow_two,sqrt_sq hp.le]
 field_simp [hp.ne',(sqrt_pos.mpr hl).ne'] <;> ring
theorem classical_shapes {N J:ℕ}(hN:0<N)(h:J≤N)(s c:ℝ)(hs:s^2+c^2=1)(hj:(J:ℝ)=N*c^2):
 (2*(J:ℝ)*(N:ℝ)-3*(J:ℝ)^2)/(N:ℝ)^2=c^2*(3*s^2-1) ∧
 sqrt 3*(J:ℝ)/N*s=sqrt 3*c^2*s:=by
 have hn:0<(N:ℝ):=by exact_mod_cast hN
 rw [hj];constructor
 · field_simp [hn.ne'];nlinarith [congrArg (fun x:ℝ=> x*c^2*(N:ℝ)^2) hs]
 · field_simp [hn.ne']
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.normalized3
#print axioms AdS5CFT4.Protected.GiantHHL.Color.normalized4
