import AdS5CFT4.Protected.TracelessFiveSPO

/-! At fixed charge five the entire centered multi-trace subspace
has the single possible nonzero partition 2+3: any positive product
containing a trace-one vanishes after the actual center projector.
The exact charge-five projection therefore annihilates every original
positive multipartition, not only a chosen representative. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial
open AdS5CFT4.Protected.TraceSplit (tr)
open AdS5CFT4.Protected.SingleParticle (word word_cons multiSpan projectedSingle projection_residual_in_multi projection_orthogonal_span)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical ComplexConjugate

lemma projected_spo5{N:ℕ}(hN:0<N):Traceless.project N (spo5 N)=spo5 N:=by
 unfold spo5 double23 tTrace
 simp only [map_sub,map_mul,centered_idempotent hN]
 rw [show Traceless.project N (C (coeff5 N))=C (coeff5 N) by simp [Traceless.project]]

lemma partition_five(ks:List ℕ)(hp:∀k∈ks,0<k)(hs:ks.sum=5)(hl:2≤ks.length)(h1:1∉ks):
 ks=[2,3]∨ks=[3,2]:=by
 cases ks with
 | nil=>simp at hl
 | cons a ks=>
  cases ks with
  | nil=>simp at hl
  | cons b ks=>
   have A:2≤a:=by
    have h:=hp a (by simp)
    have h':a≠1:=by intro E;exact h1 (by simp [E])
    omega
   have B:2≤b:=by
    have h:=hp b (by simp)
    have h':b≠1:=by intro E;exact h1 (by simp [E])
    omega
   simp only [List.sum_cons] at hs
   cases ks with
   | nil=>
    simp at hs
    have H:(a=2∧b=3)∨(a=3∧b=2):=by omega
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>simp
   | cons c cs=>
    have h:=hp c (by simp)
    have h':c≠1:=by intro E;exact h1 (by simp [E])
    simp only [List.sum_cons] at hs
    omega

theorem spo5_all_multiparts{N:ℕ}(hN:0<N)(ks:List ℕ)(hp:∀k∈ks,0<k)(hs:ks.sum=5)(hl:2≤ks.length):
 Gaussian.inner (spo5 N) (word N ks)=0:=by
 calc _=Gaussian.inner (Traceless.project N (spo5 N)) (word N ks):=by rw [projected_spo5 hN]
      _=Gaussian.inner (spo5 N) (Traceless.project N (word N ks)):=centered_self_adjoint _ _ _
      _=_:=by
       by_cases h:1∈ks
       · rw [projected_word_has_one hN ks h];simp [Gaussian.inner_coeff]
       · rcases partition_five ks hp hs hl h with h|h
         · rw [h]
           change Gaussian.inner (spo5 N) (Traceless.project N (tr N 2*(tr N 3*1)))=_
           rw [mul_one,map_mul]
           exact spo5_orth hN
         · rw [h]
           change Gaussian.inner (spo5 N) (Traceless.project N (tr N 3*(tr N 2*1)))=_
           rw [mul_one,map_mul,mul_comm (Traceless.project N (tr N 3))]
           exact spo5_orth hN

lemma center_residual_five(N:ℕ):tTrace N 5-spo5 N=C (coeff5 N)*double23 N:=by unfold spo5;ring

#print axioms spo5_all_multiparts
end AdS5CFT4.Protected.OneBridge
