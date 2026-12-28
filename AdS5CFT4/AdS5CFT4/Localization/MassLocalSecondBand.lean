import AdS5CFT4.Localization.MassLocalChargeFour
import AdS5CFT4.Localization.MassQuartic
/-! # Genuine two-loop remainder for the massive chiral norm
Subtract the first Barnes coefficient after the actual integration.
The original all-point bracket controls the next coefficient by the
true sixth gap moment under the full squared polynomial insertion.
No small-Cartan region, asymptotic interchange, or fitted N-data.
-/
noncomputable section
open Real Filter Finset MeasureTheory MvPolynomial Set
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MassKernel MassPairs MassAction MassHessian

def gapPoly(N k:ℕ):Poly N:=∑i:Fin N,∑j:Fin N,(X i-X j)^k
theorem gapPoly_eval{N:ℕ}(k:ℕ)(x:cartan N):eval x (gapPoly N k)=pair k x:=by
  simp [gapPoly,pair]

theorem poly_pair_int{N:ℕ}(p:Poly N)(k:ℕ):
    Integrable (fun x:cartan N↦eval x p*pair k x) (weylMeasure N):=by
  simpa only [polynomial,map_mul,gapPoly_eval] using signed_int (polynomial (p*gapPoly N k))

def rawMixed{N:ℕ}(p:Poly N)(s:ℝ):ℝ:=∫x:cartan N,eval x (p*p)*MassAction.insert s x ∂weylMeasure N
def gapMixed{N:ℕ}(p:Poly N)(k:ℕ):ℝ:=∫x:cartan N,eval x (p*p)*pair k x ∂weylMeasure N

theorem raw_second_band{N:ℕ}(p:Poly N)(s:ℝ):
    6*s^2*moment 3*gapMixed p 2-10*s^4*moment 5*gapMixed p 4≤rawMixed p s ∧
    rawMixed p s≤6*s^2*moment 3*gapMixed p 2-10*s^4*moment 5*gapMixed p 4+14*s^6*moment 7*gapMixed p 6:=by
  let A:=6*s^2*moment 3
  let B:=10*s^4*moment 5
  let C:=14*s^6*moment 7
  let f:=fun x:cartan N↦eval x (p*p)*pair 2 x
  let g:=fun x:cartan N↦eval x (p*p)*pair 4 x
  let h:=fun x:cartan N↦eval x (p*p)*pair 6 x
  have I:= (poly_pair_int (p*p) 2).const_mul A
  have J:= (poly_pair_int (p*p) 4).const_mul B
  have K:= (poly_pair_int (p*p) 6).const_mul C
  have R:= signed_insert_int (polynomial (p*p)) s
  have H(x:cartan N):0≤eval x (p*p):=by simp [map_mul,←pow_two,sq_nonneg]
  have L(x:cartan N):(A*f x-B*g x)≤eval x (p*p)*MassAction.insert s x:=by
    have E:=mul_le_mul_of_nonneg_left (MassPerturbation.point_bounds x s).1 (H x)
    unfold A B f g
    linarith only [E]
  have U(x:cartan N):eval x (p*p)*MassAction.insert s x≤(A*f x-B*g x)+C*h x:=by
    have E:=mul_le_mul_of_nonneg_left (MassPerturbation.point_bounds x s).2.2 (H x)
    unfold A B C f g h
    linarith only [E]
  have D:=integral_mono (I.sub J) R L
  have E:=integral_mono R ((I.sub J).add K) U
  rw [integral_add' (I.sub J) K] at E
  simp only [Pi.sub_apply,integral_sub I J,integral_const_mul] at D E
  exact ⟨D,E⟩

theorem raw_second_limit{N:ℕ}(p:Poly N):
    Tendsto (fun s:ℝ↦(rawMixed p s-6*s^2*moment 3*gapMixed p 2)/s^4)
      (𝓝[≠] 0) (𝓝 (-10*moment 5*gapMixed p 4)):=by
  have T:Tendsto (fun s:ℝ↦-10*moment 5*gapMixed p 4+14*s^2*moment 7*gapMixed p 6)
      (𝓝[≠] 0) (𝓝 (-10*moment 5*gapMixed p 4)):=by
    have C:Continuous (fun s:ℝ↦-10*moment 5*gapMixed p 4+14*s^2*moment 7*gapMixed p 6):=by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz:0<s^4:=by rw [show 4=2*2 by decide,pow_mul];exact pow_pos (sq_pos_of_ne_zero hs) 2
    apply (le_div_iff₀ nz).2
    linarith only [(raw_second_band p s).1]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz:0<s^4:=by rw [show 4=2*2 by decide,pow_mul];exact pow_pos (sq_pos_of_ne_zero hs) 2
    apply (div_le_iff₀ nz).2
    linarith only [(raw_second_band p s).2]

theorem read_gapMixed{N:ℕ}(p:Poly N)(k:ℕ):
    gapMixed p k/partition N=MatrixStein.W ((p*p)*gapPoly N k):=by
  simp [MatrixStein.measured,gapMixed,gapPoly_eval]

def firstJet{N:ℕ}(p:Poly N):ℝ:=
  6*moment 3*(MatrixStein.W ((p*p)*gapPoly N 2)-MatrixStein.W (p*p)*P N 2)
def secondJet{N:ℕ}(p:Poly N):ℝ:=
  -10*moment 5*(MatrixStein.W ((p*p)*gapPoly N 4)-MatrixStein.W (p*p)*P N 4)

theorem local_second_limit{N:ℕ}(p:Poly N):
    Tendsto (fun s:ℝ↦(localCurvature (p*p) s-s^2*firstJet p)/s^4)
      (𝓝[≠] 0) (𝓝 (secondJet p)):=by
  have A:=(raw_second_limit p).div_const (partition N)
  have B:=((raw_second_limit (1:Poly N)).div_const (partition N)).const_mul (MatrixStein.W (p*p))
  have H:=A.sub B
  have E(k:ℕ):gapMixed (1:Poly N) k/partition N=P N k:=by simp [gapMixed,P]
  have V(s:ℝ):rawMixed (1:Poly N) s/partition N=response N s:=by simp [rawMixed,response]
  have F(s:ℝ):localCurvature (p*p) s=rawMixed p s/partition N-MatrixStein.W (p*p)*response N s:=by
    unfold localCurvature curvatureCov
    rw [show expectation0 (polynomial (p*p))=MatrixStein.W (p*p) from measured_read _]
    rfl
  have I(s:ℝ):(localCurvature (p*p) s-s^2*firstJet p)/s^4=
      (rawMixed p s-6*s^2*moment 3*gapMixed p 2)/s^4/partition N-
      MatrixStein.W (p*p)*((rawMixed (1:Poly N) s-6*s^2*moment 3*gapMixed (1:Poly N) 2)/s^4/partition N):=by
    rw [F,firstJet,←read_gapMixed p 2,←E 2,←V]
    ring
  simp_rw [I]
  convert H using 1
  unfold secondJet
  rw [←read_gapMixed p 4,←E 4]
  ring

#print axioms raw_second_limit
#print axioms local_second_limit
end AdS5CFT4.Localization.MassLocal
