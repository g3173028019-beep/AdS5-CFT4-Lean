import AdS5CFT4.Perturbative.TextureCircle
import AdS5CFT4.Perturbative.TwoFlavorWick
import AdS5CFT4.Protected.PlanarTraceLimit
import AdS5CFT4.Perturbative.PPWaveTranslation

/-! # The spin scalar product is measured by the leading two-matrix trace Gram

The finite-N Gram is the previous exact two-flavor Gaussian, with arbitrary
site occupation and all Wick sewings retained before taking the limit.
At fixed L only color matchings commuting with the single-trace cycle survive.
For a cyclicly projected ket the measured color Gram reduces to the spin
inner product times a common positive centralizer multiplicity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Texture
open AdS5CFT4.Protected AdS4CFT3.M2AllRankTraceGram AdS4CFT3.M2ActualProtectedTracePolynomialFeatures
open ColorLoops TwoFlavorWick BargmannTransport Matrix Filter Finset Complex MvPolynomial
open scoped Topology BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false

def spin {n : ℕ} (s : Finset (Fin n)) (i : Fin n) := decide (i∈s)

theorem aligned {n : ℕ} (s t : Finset (Fin n)) (p : TraceType n) :
    spin t ∘ p=spin s ↔ t=s.map p.toEmbedding := by
  constructor
  · intro e
    ext j
    have x:=congrFun e (p.symm j)
    simpa [Function.comp_def,spin,Finset.mem_map_equiv] using x
  · rintro rfl
    funext i
    simp [spin,Finset.mem_map_equiv]

private theorem Nratio (a b : ℕ) (h : a≤b) :
    Tendsto (fun N : ℕ=>(N:ℂ)^a/(N:ℂ)^b) atTop (𝓝 (if a=b then 1 else 0)) := by
  by_cases e : a=b
  · subst b; simp only [ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (div_self (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))).symm
  · rw [if_neg e]
    have l:= (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (b-a)
    apply (show Tendsto (fun N : ℕ=>((N:ℂ)⁻¹)^(b-a)) atTop (𝓝 0) by simpa [show b-a≠0 by omega] using l).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have nz : (N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
    rw [inv_pow,eq_div_iff (pow_ne_zero _ nz),show b=b-a+a by omega]
    simp [pow_add,←mul_assoc,nz]

def survive {n : ℕ} (τ p : TraceType n) (s t : Finset (Fin n)) : ℂ :=
  if τ*p=p*τ then (if t=s.map p.toEmbedding then 1 else 0) else 0

theorem spin_pair_limit {n : ℕ} (s t : Finset (Fin n)) (τ : TraceType n) :
    Tendsto (fun N : ℕ=>Gaussian.inner (operator (N:=N) (spin s) τ) (operator (spin t) τ)/(N:ℂ)^n)
      atTop (𝓝 (∑ p : TraceType n,survive τ p s t)) := by
  have one (p : TraceType n) :
      Tendsto (fun N : ℕ=>(if spin t ∘ p=spin s then (N:ℂ)^(cycles (loopPerm τ τ p)) else 0)/(N:ℂ)^n)
        atTop (𝓝 (survive τ p s t)) := by
    by_cases e : t=s.map p.toEmbedding
    · simpa [aligned,e,survive,Planar.maximal_loops,Planar.loop_one] using
        Nratio (cycles (loopPerm τ τ p)) n (Planar.cycles_le _)
    · simp [aligned,e,survive]
  simpa [measured_two_flavor,Finset.sum_div] using
    (tendsto_finsetSum (univ : Finset (TraceType n)) (fun p _=>one p))

def colorPacket {n : ℕ} (N : ℕ) (τ : TraceType n) (a : Finset (Fin n)→ℂ) : MatrixPoly (N+N) :=
  ∑ s : Finset (Fin n), MvPolynomial.C (a s)*operator (N:=N) (spin s) τ

theorem multiply_bra {β : Type*} [Fintype β] [DecidableEq β] (c : ℂ) (p q : MvPolynomial β ℂ) :
    Gaussian.inner (C c*p) q=conj c*Gaussian.inner p q := by
  rw [←inner_conj,PPWave.gram_scalar_right,map_mul,inner_conj]

def packetLead {n : ℕ} (τ : TraceType n) (a b : Finset (Fin n)→ℂ) :=
  ∑ s : Finset (Fin n), ∑ t : Finset (Fin n),conj (a s)*b t*(∑ p : TraceType n,survive τ p s t)

theorem packet_limit {n : ℕ} (τ : TraceType n) (a b : Finset (Fin n)→ℂ) :
    Tendsto (fun N : ℕ=>Gaussian.inner (colorPacket N τ a) (colorPacket N τ b)/(N:ℂ)^n)
      atTop (𝓝 (packetLead τ a b)) := by
  have eq (N : ℕ) :
      Gaussian.inner (colorPacket N τ a) (colorPacket N τ b)/(N:ℂ)^n=
      ∑ s : Finset (Fin n),∑ t : Finset (Fin n),conj (a s)*b t*
      (Gaussian.inner (operator (N:=N) (spin s) τ) (operator (spin t) τ)/(N:ℂ)^n) := by
    unfold colorPacket
    rw [inner_sum_left]
    simp only [inner_sum_right,multiply_bra,PPWave.gram_scalar_right,Finset.sum_div]
    apply Finset.sum_congr rfl;intro s _
    apply Finset.sum_congr rfl;intro t _;ring
  simp_rw [eq]
  exact tendsto_finsetSum _ (fun s _=>tendsto_finsetSum _ (fun t _=>(spin_pair_limit s t τ).const_mul _))

theorem cyclic_leading {n : ℕ} (τ : TraceType n) (a b : Finset (Fin n)→ℂ)
    (hb : ∀ p : TraceType n,τ*p=p*τ→∀ s,b (s.map p.toEmbedding)=b s) :
    packetLead τ a b=(Planar.leadingCount τ τ:ℂ)*(∑ s : Finset (Fin n),conj (a s)*b s) := by
  have h (s : Finset (Fin n)) (p : TraceType n) :
      (∑ t : Finset (Fin n),conj (a s)*b t*survive τ p s t)=
        if τ*p=p*τ then conj (a s)*b s else 0 := by
    by_cases c : τ*p=p*τ
    · simp [survive,c,mul_ite,hb p c s]
    · simp [survive,c]
  unfold packetLead
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [h,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Planar.leadingCount,Fintype.card_subtype]

end AdS5CFT4.Perturbative.Texture
#print axioms AdS5CFT4.Perturbative.Texture.packet_limit
#print axioms AdS5CFT4.Perturbative.Texture.cyclic_leading
