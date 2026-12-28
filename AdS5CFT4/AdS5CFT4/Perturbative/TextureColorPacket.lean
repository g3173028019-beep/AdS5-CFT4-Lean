import AdS5CFT4.Perturbative.TextureTraceGram
import Mathlib.GroupTheory.Perm.Fin

/-! # Actual Gaussian matrix-trace readout of the projected two-spin texture

For the single cycle, every leading color matching sends any site to a cyclic
translate. Its action on the equal-occupation phase is exactly trivial. The
universal cyclic color multiplicity cancels in the normalized matrix element.
The color limit is taken at each fixed length; none of these estimates is
asserted uniform in length. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Texture
open AdS5CFT4.Protected AdS4CFT3.M2AllRankTraceGram
open Finset Filter Complex Matrix BargmannTransport
open scoped Topology BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false

def projected (k : ℕ) (m : ℤ) (s : Finset (Fin (L k))) :=
  if s.card=k+1 then amp (character k m) s else 0
def Hword (k : ℕ) (a : Finset (Fin (L k))→ℂ) (s : Finset (Fin (L k))) :=
  ∑ i : Fin (L k),(a s-a (flip i (finRotate (L k) i) s))

theorem char_iterate (k : ℕ) (m : ℤ) (n : ℕ) (i : Fin (L k)) :
    character k m ((finRotate (L k)^n) i)=twist k m^n*character k m i := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,successive,ih,pow_succ'];ring

theorem commuting_character (k : ℕ) (m : ℤ) (p : TraceType (L k))
    (h : finRotate (L k)*p=p*finRotate (L k)) (i : Fin (L k)) :
    character k m (p i)=character k m (p 0)*character k m i := by
  let τ:=finRotate (L k)
  have hc : Equiv.Perm.IsCycle τ:=isCycle_finRotate_of_le (by unfold L;omega)
  have all (i : Fin (L k)) : τ i≠i := (distinct_next k i).symm
  obtain ⟨n,e⟩:=(hc.sameCycle (all 0) (all i)).exists_nat_pow_eq
  have c : Commute p τ := h.symm
  have eq:=congrArg (fun q : TraceType (L k)=>q 0) (c.pow_right n).eq
  change p ((τ^n) 0)=(τ^n) (p 0) at eq
  rw [←e,eq,char_iterate,char_iterate]
  simp [character,mul_comm]

theorem commuting_projected (k : ℕ) (m : ℤ) (p : TraceType (L k))
    (h : finRotate (L k)*p=p*finRotate (L k)) (s : Finset (Fin (L k))) :
    projected k m (s.map p.toEmbedding)=projected k m s := by
  by_cases e : s.card=k+1
  · simp only [projected,Finset.card_map,e,ite_true,amp,Finset.prod_map,Equiv.coe_toEmbedding]
    rw [Finset.prod_congr rfl (fun i _=>commuting_character k m p h i),Finset.prod_mul_distrib,Finset.prod_const,e]
    have u : character k m (p 0)^(k+1)=1 := by
      unfold character
      rw [←pow_mul,Nat.mul_comm,pow_mul,twist_half,one_pow]
    rw [u,one_mul]
  · simp [projected,e]

theorem leading_bra {n : ℕ} (τ : TraceType n) (a b : Finset (Fin n)→ℂ)
    (h : ∀ p : TraceType n,τ*p=p*τ→∀ s,a (s.map p.toEmbedding)=a s) :
    Tendsto (fun N : ℕ=>Gaussian.inner (colorPacket N τ a) (colorPacket N τ b)/(N:ℂ)^n)
      atTop (𝓝 ((Planar.leadingCount τ τ:ℂ)*∑ s : Finset (Fin n),conj (a s)*b s)) := by
  have Q:=packet_limit τ b a
  rw [cyclic_leading τ b a h] at Q
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp Q
  simpa [Function.comp_def,map_div,inner_conj,mul_comm] using C

theorem projected_mass (k : ℕ) (m : ℤ) :
    (∑ s : Finset (Fin (L k)),conj (projected k m s)*projected k m s)=
    ((L k).choose (k+1):ℂ) := by
  have F (s : Finset (Fin (L k))) : conj (projected k m s)*projected k m s=
      if s∈slice (Fin (L k)) (k+1) then (1:ℂ) else 0 := by
    by_cases e : s.card=k+1 <;> simp [projected,e,slice,unit_amp _ (character_unit k m)]
  simp [F,slice]

theorem projected_form (k : ℕ) (m : ℤ) :
    (∑ s : Finset (Fin (L k)),conj (projected k m s)*Hword k (projected k m) s)=
    ∑ i : Fin (L k),localGram (character k m) i (finRotate (L k) i) (k+1) := by
  simp only [Hword,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  let j:=finRotate (L k) i
  have F (s : Finset (Fin (L k))) :
      conj (projected k m s)*(projected k m s-projected k m (flip i j s))=
      if s∈slice (Fin (L k)) (k+1) then conj (amp (character k m) s)*
        (amp (character k m) s-amp (character k m) (flip i j s)) else 0 := by
    by_cases e : s.card=k+1 <;> simp [projected,e,slice,flip]
  simp only [←show j=finRotate (L k) i from rfl,F,Finset.sum_ite_mem,Finset.univ_inter,localGram]

theorem self_count_positive {n : ℕ} (τ : TraceType n) : 0<Planar.leadingCount τ τ := by
  unfold Planar.leadingCount;apply Fintype.card_pos_iff.mpr
  exact ⟨1,by simp⟩

theorem true_color_expectation (k : ℕ) (m : ℤ) :
    let τ:=finRotate (L k)
    let a:=projected k m
    Tendsto (fun N : ℕ=>Gaussian.inner (colorPacket N τ a) (colorPacket N τ (Hword k a))/
      Gaussian.inner (colorPacket N τ a) (colorPacket N τ a)) atTop (𝓝 (avg k m)) := by
  dsimp only
  let τ:=finRotate (L k)
  let a:=projected k m
  have num:=leading_bra τ a (Hword k a) (commuting_projected k m)
  have den:=leading_bra τ a a (commuting_projected k m)
  rw [projected_form] at num
  rw [projected_mass] at den
  have c : (Planar.leadingCount τ τ:ℂ)≠0:=by exact_mod_cast (self_count_positive τ).ne'
  have p : (((L k).choose (k+1):ℕ):ℂ)≠0 := by exact_mod_cast (Nat.choose_pos (show k+1≤L k by unfold L;omega)).ne'
  have Q:=num.div den (mul_ne_zero c p)
  rw [mul_div_mul_left _ _ c] at Q
  have V : avg k m=(∑ i,localGram (character k m) i (finRotate (L k) i) (k+1)) / ((L k).choose (k+1):ℂ) := by
    rw [avg,gram_mass _ (character_unit k m),Fintype.card_fin]
  rw [V]
  apply Q.congr'
  filter_upwards [eventually_ge_atTop 1] with N t
  have nz : (N:ℂ)^(L k)≠0 :=pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega))
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ nz _ _

end AdS5CFT4.Perturbative.Texture
#print axioms AdS5CFT4.Perturbative.Texture.true_color_expectation
