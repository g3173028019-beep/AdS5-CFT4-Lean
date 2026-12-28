import AdS5CFT4.Perturbative.QSCComplexLineTransport
import AdS5CFT4.Perturbative.QSCKonishiCanonicalMixed

/-! The entire complex-parameter mixed solution is
not an arbitrary new branch: it equals the previously
constructed canonical normalized actual solution.
Use true physical high-chart equality, the actual
summable transfer, and downward QQ at any height. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem LaurentLine.eventualChart(T:LaurentLine)(u:ℂ):
    ∃H:ℝ,1≤H ∧ ∀z,Above H z→T.P u z=physicalPChart (T.p u) z ∧
      T.R u z=physicalRChart (T.r u) z:=by
  obtain ⟨K,J⟩:=laurentP_eventual_chart T.g T.gPos (T.f u)
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro z Z
  have P:T.P u z=physicalPChart (T.p u) z:=J z ((le_max_right _ _).trans_lt Z)
  refine ⟨P,?_⟩
  change chiAction (T.P u z)=physicalRChart (T.r u) z
  rw [P]
  exact chiAction_physical_chart _ _

theorem LaurentLine.highChain(T:LaurentLine)(u z:ℂ)(H:ℝ)(Z:Above H z)
    (C:∀w,Above H w→T.P u w=physicalPChart (T.p u) w ∧ T.R u w=physicalRChart (T.r u) w)(n:ℕ):
    zChain (T.P u) (T.R u) z n=zChain (physicalPChart (T.p u)) (physicalRChart (T.r u)) z n:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zChain,zChain,ih,zTransfer,zTransfer]
    have N:Above H (rising z n+I/2):=by
      have A:=above_rising H z Z n
      unfold Above at *
      simp [Complex.add_im,Complex.div_im]
      linarith
    rw [(C _ N).1,(C _ N).2]

theorem ComplexLineSeeds.limitHighCanonical {T:LaurentLine}(S:ComplexLineSeeds T 16)(u:ℂ)
    (B:SeedBounds (ComplexLineSeeds.at S u))(H:ℝ)(H1:1≤H)
    (Safe:∀w,Above H w→High B.radius w)
    (C:∀w,Above H w→T.P u w=physicalPChart (T.p u) w ∧ T.R u w=physicalRChart (T.r u) w)
    (z:ℂ)(Z:Above H z):
    ComplexLineSeeds.limit S z u=(ComplexLineSeeds.at S u).highQ z:=by
  have Z0:0<z.im:=by unfold Above at Z;linarith
  have N:∀w,T.r u w⬝ᵥT.p u w=0:=fun w=>chiAction_null _
  have A:=high_finite_iterate_limit (ComplexLineSeeds.at S u) B T.dLow T.dHigh N z (Safe z Z)
  have V:Tendsto (fun n=>ComplexLineSeeds.finite S z n u) atTop
      (𝓝 ((ComplexLineSeeds.at S u).highQ z)):=by
    apply A.congr
    intro n
    unfold ComplexLineSeeds.finite
    rw [T.highChain u z H Z C n]
  exact tendsto_nhds_unique (ComplexLineSeeds.limitAt S z Z0 u) V

theorem ComplexLineSeeds.limitAtAnyHeight {T:LaurentLine}(S:ComplexLineSeeds T 16)(u z:ℂ)(Z:0<z.im)(n:ℕ):
    ComplexLineSeeds.limit S z u=zChain (T.P u) (T.R u) z n*ComplexLineSeeds.limit S (rising z n) u:=by
  induction n with
  | zero => simp [zChain,rising_zero]
  | succ n ih =>
    rw [zChain,rising_succ,Matrix.mul_assoc,←ComplexLineSeeds.limitTransport S (rising z n) (by rw [rising_im];positivity) u]
    exact ih

theorem ComplexLineSeeds.actualCanonical {T:LaurentLine}(S:ComplexLineSeeds T 16)(u:ℂ):
    ∃(B:SeedBounds (ComplexLineSeeds.at S u))(H:ℝ),
      (∀w,Above H w→High B.radius w) ∧
      (∀w,Above H w→(ComplexLineSeeds.at S u).highQ w=
        zTransfer (T.P u) (T.R u) w*(ComplexLineSeeds.at S u).highQ (w+I)) ∧
      ∀z,0<z.im→ComplexLineSeeds.limit S z u=
        extendUpper (T.P u) (T.R u) (ComplexLineSeeds.at S u).highQ H z:=by
  let A:=ComplexLineSeeds.at S u
  have L:∀a,T.p u 0 a*T.r u 0 a=kinProducts T.d a:=by
    rw [T.pLeading,T.rLeading]
    exact kinInputA_products T.d
  obtain ⟨B⟩:=seed_bounds_exist A (T.pEven u) (T.rEven u) T.dLow T.dHigh L
  obtain ⟨H0,H1,C⟩:=T.eventualChart u
  let H:=max H0 B.radius⁻¹
  have HH:1≤H:=H1.trans (le_max_left _ _)
  have Safe(w:ℂ)(W:Above H w):High B.radius w:=⟨HH.trans_lt W,(le_max_right _ _).trans_lt W⟩
  have C0(w:ℂ)(W:Above H w):T.P u w=physicalPChart (T.p u) w ∧ T.R u w=physicalRChart (T.r u) w:=
    C w ((le_max_left _ _).trans_lt W)
  have N(w:ℂ):T.r u w⬝ᵥT.p u w=0:=chiAction_null _
  have K(w:ℂ)(W:Above H w):A.highQ w=zTransfer (T.P u) (T.R u) w*A.highQ (w+I):=by
    have W1:Above H (w+I/2):=by unfold Above at *;simp [Complex.add_im,Complex.div_im];linarith
    rw [zTransfer,(C0 _ W1).1,(C0 _ W1).2]
    exact high_actual_transport A B T.dLow T.dHigh N w (Safe w W)
  refine ⟨B,H,Safe,K,?_⟩
  intro z Z
  let n:=heightIndex H z
  rw [ComplexLineSeeds.limitAtAnyHeight S u z Z n,
    ComplexLineSeeds.limitHighCanonical S u B H HH Safe C0 (rising z n) (heightIndex_spec H z)]
  rfl

#print axioms ComplexLineSeeds.actualCanonical
end AdS5CFT4.Perturbative.QSC.MixedQ
