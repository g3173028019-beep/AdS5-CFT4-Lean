import AdS5CFT4.Perturbative.WheelAngularBox
import AdS5CFT4.Perturbative.WheelPropagator

/-! # Simultaneous angular cutoff on the four physical rim edges

All four angular indices are initially independent. Exact angular
integration leaves one common index with coefficient 1/(n+1)². -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real MeasureTheory Finset
open scoped Chart
set_option linter.unusedSimpArgs false

def atom (r s u v:ℝ) (i j k l : ℕ) (P : Angles):=
  (r^i*s^j*u^k*v^l)*onRim (wave i) (wave j) (wave k) (wave l) P

theorem atom_integrable (r s u v:ℝ) (i j k l:ℕ) : Integrable (atom r s u v i j k l):=by
  have A (n:ℕ):Continuous (wave n):=wave_cont n
  have F:Continuous (atom r s u v i j k l):=by unfold atom onRim onPair dot;fun_prop
  exact F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem atom_integral (r s u v:ℝ) (i j k l:ℕ) :
    (∫P:Angles,atom r s u v i j k l P)=
      if j=i then if k=i then if l=i then (r*s*u*v)^i/((i:ℝ)+1)^2 else 0 else 0 else 0:=by
  unfold atom;rw [integral_const_mul];change _*angular _ _ _ _=_
  rw [diagonal];split_ifs <;>simp_all [mul_pow] <;> ring

theorem cutoff_at (r s u v:ℝ) (N:ℕ) (P:Angles) :
    onRim (trunc r N) (trunc s N) (trunc u N) (trunc v N) P=
      ∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,atom r s u v l k j i P:=by
  have E (r a:ℝ) : trunc r N a=∑i:Fin N,spectral r i a:=by
    exact (Fin.sum_univ_eq_sum_range (fun i=>spectral r i a) N).symm
  simp only [onRim,onPair,E,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _
  unfold atom onRim onPair spectral;ring

theorem cutoff_angular (r s u v:ℝ) (N:ℕ) :
    angular (trunc r N) (trunc s N) (trunc u N) (trunc v N)=
      ∑ n∈range N,(r*s*u*v)^n/((n:ℝ)+1)^2:=by
  unfold angular;simp_rw [cutoff_at]
  let A:=fun i j k l:Fin N=>atom r s u v l k j i
  have I (i j k l:Fin N):Integrable (A i j k l):=atom_integrable _ _ _ _ _ _ _ _
  have I1 (i j k:Fin N):Integrable (fun P=>∑l:Fin N,A i j k l P):=integrable_finsetSum _ (fun l _=>I i j k l)
  have I2 (i j:Fin N):Integrable (fun P=>∑k:Fin N,∑l:Fin N,A i j k l P):=integrable_finsetSum _ (fun k _=>I1 i j k)
  have I3 (i:Fin N):Integrable (fun P=>∑j:Fin N,∑k:Fin N,∑l:Fin N,A i j k l P):=integrable_finsetSum _ (fun j _=>I2 i j)
  change (∫P:Angles,∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,A i j k l P)=_
  rw [integral_finsetSum _ (fun i _=>I3 i)]
  simp_rw [integral_finsetSum _ (fun j _=>I2 _ j)]
  simp_rw [integral_finsetSum _ (fun k _=>I1 _ _ k)]
  simp_rw [integral_finsetSum _ (fun l _=>I _ _ _ l)]
  have E (i j k l:Fin N) : (∫P:Angles,A i j k l P)=
      if j=i then if k=i then if l=i then (r*s*u*v)^i.val/((i:ℝ)+1)^2 else 0 else 0 else 0:=by
    dsimp [A];rw [atom_integral];split_ifs <;> first | rfl | (exfalso;omega) | (have h:i=l:=Fin.ext (by omega);subst l;rfl)
  simp_rw [E]
  simp only [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const_zero]
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>(r*s*u*v)^i/((i:ℝ)+1)^2) N

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.cutoff_angular
