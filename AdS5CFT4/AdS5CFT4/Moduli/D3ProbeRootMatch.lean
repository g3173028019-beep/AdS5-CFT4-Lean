import AdS5CFT4.Moduli.D3ProbeQuartic
import AdS5CFT4.Moduli.D3SchwingerQuartic
import AdS5CFT4.Moduli.D3LandauSemigroup

/-! The U(N+1)→U(N)×U(1) Coulomb slice. The multiplicity of unit
charged massive W complexes is derived from the adjoint color bracket.
The conjugate orientations are not counted twice. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Matrix Filter
open scoped Topology
open AdS5CFT4.Moduli.Schwinger

def probeStack (N:ℕ) (p:RealSix) : Positions (N+1) := Fin.cases p (fun _↦0)
def probeCharge (N:ℕ) : Color (N+1) := diagonal (Fin.cases (1:ℂ) (fun _↦0))
def rows (N:ℕ) : (Fin N→ℂ) →ₗ[ℂ] Color (N+1) where
  toFun v := of (fun i j↦if i=0 then Fin.cases 0 v j else 0)
  map_add' f g := by
    apply Matrix.ext; intro i j
    by_cases h:i=0 <;> refine Fin.cases ?_ (fun b↦?_) j <;> simp [h]
  map_smul' t f := by
    apply Matrix.ext; intro i j
    by_cases h:i=0 <;> refine Fin.cases ?_ (fun b↦?_) j <;> simp [h]

theorem charged_roots (N:ℕ) (X:Color (N+1)) :
    bracket (probeCharge N) X=X ↔ X ∈ LinearMap.range (rows N) := by
  have ev (i j:Fin (N+1)) : bracket (probeCharge N) X i j =
      (Fin.cases (1:ℂ) (fun _↦0) i)*X i j-X i j*(Fin.cases (1:ℂ) (fun _↦0) j) := by
    simp only [bracket,probeCharge,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  constructor
  · intro h
    refine ⟨fun b↦X 0 b.succ,?_⟩
    have he (i j : Fin (N+1)) := (ev i j).symm.trans (congrArg (fun A:Color (N+1)↦A i j) h)
    apply Matrix.ext; intro i j
    refine Fin.cases ?_ (fun a↦?_) i <;> refine Fin.cases ?_ (fun b↦?_) j
    · simpa [rows] using he 0 0
    · simp [rows]
    · have hz:=he a.succ 0; simp at hz
      simp [rows]; linear_combination (1/2:ℂ)*hz
    · simpa [rows] using he a.succ b.succ
  · rintro ⟨v,rfl⟩
    apply Matrix.ext; intro i j; rw [ev]
    refine Fin.cases ?_ (fun a↦?_) i <;> refine Fin.cases ?_ (fun b↦?_) j <;> simp [rows]

theorem charged_rank (N:ℕ) : Module.finrank ℂ (LinearMap.range (rows N))=N := by
  have inj : Function.Injective (rows N) := by
    intro f g h; funext i
    simpa [rows] using congrArg (fun A:Color (N+1)↦A 0 i.succ) h
  simpa using (LinearEquiv.ofInjective (rows N) inj).symm.finrank_eq

theorem charged_mass_sq {N:ℕ} (p:RealSix) (n:Fin N) :
    massSq (displacement (probeStack N p) 0 n.succ)=massSq p ∧
    massSq (displacement (probeStack N p) n.succ 0)=massSq p := by
  simp only [massSq,displacement,probeStack,Fin.cases_zero,Fin.cases_succ,Pi.zero_apply,
    sub_zero,zero_sub,even_two.neg_pow] <;> trivial

def weakStack (N:ℕ) (p:RealSix) (B:ℝ) :=
  ∑ a:Fin N,singleRoot (Real.sqrt (massSq (displacement (probeStack N p) 0 a.succ))) B

theorem classical_DBI_vs_SYM_one_loop {gs α C r:ℝ} (hg:0<gs) (hα:0<α) (hr:0<r)
    (N:ℕ) (p:RealSix) (hp:p≠0)
    (flux : magneticFiveFlux gs 1 C r=(2*Real.pi)^4*α^2*N) :
    let M:=Real.sqrt (massSq p)
    Tendsto (fun B↦(magneticDifference gs α C M B-weakStack N p B)/B^4)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun B↦weakStack N p B/B^4) (𝓝[≠] 0) (𝓝 ((N:ℝ)/(16*Real.pi^2*M^4))) := by
  dsimp only
  let M:=Real.sqrt (massSq p)
  have hM : 0<M := Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _↦sq_nonneg (p i))) (massSq_ne_of_nonzero hp).symm)
  have sweak : ∀B,weakStack N p B=(N:ℝ)*singleRoot M B := by
    intro B; simp [weakStack,fun a:Fin N↦(charged_mass_sq p a).1,M]
  have weak := (true_weak_quartic hM).const_mul (N:ℝ)
  have w : Tendsto (fun B↦weakStack N p B/B^4) (𝓝[≠] 0) (𝓝 ((N:ℝ)/(16*Real.pi^2*M^4))) := by
    convert weak using 1
    · funext B; rw [sweak]; ring
    · ring
  have b := (D3_probe_quartic hg hα hM hr N flux).1
  refine ⟨?_,w⟩
  simpa [sub_div] using b.sub w

#print axioms charged_rank
#print axioms classical_DBI_vs_SYM_one_loop
end AdS5CFT4.Moduli.Probe4
