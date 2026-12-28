import AdS5CFT4.Perturbative.QSCNLOMuExteriorRows

/-! The full external Γ′ solution has the exact previously 
verified two-bank cut values. Polynomial and genuinely
periodic pieces are continuous; each nontrivial atom uses
the physical regular-plus-Cauchy contour limit. This binds
one and the same μ representative to its shift and cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real Filter
open AdS5CFT4.Perturbative.QSC.ShortCut (upperSide lowerSide upperRoot upperRoot_map)
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (uniformU speriod besselA besselB yy primU poly13 xy_same_u)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem ge_bank_generic(g:ℝ)(G:0<g)(ε z x:ℂ)(l:Filter ℂ)
    (U:uniformU g z=x)(T:Tendsto (fun u:ℂ=>u) l (𝓝 x))
    (B:∀d:Data,Tendsto (gammaExterior g d) l (𝓝 (gammaBoundary g d z))):
    Tendsto (ge12 g G ε) l (𝓝 (gb12 g G ε z)) ∧
    Tendsto (ge13 g ε) l (𝓝 (gb13 g ε z)) ∧
    Tendsto (ge14 g G ε) l (𝓝 (gb14 g G ε z)) ∧
    Tendsto (ge24 g G ε) l (𝓝 (gb24 g G ε z)) ∧
    Tendsto (ge34 g G ε) l (𝓝 (gb34 g G ε z)):=by
  let c:=2*π*g
  have C:0<c:=by dsimp [c];positivity
  have S:Tendsto speriod l (𝓝 (speriod x)):=
    (show Continuous speriod by unfold speriod Complex.sinh;fun_prop).continuousAt.tendsto.comp T
  have P:Tendsto (poly13 g) l (𝓝 (poly13 g x)):=
    (show Continuous (poly13 g) by unfold poly13;fun_prop).continuousAt.tendsto.comp T
  have Q:Tendsto (primU g) l (𝓝 (primU g x)):=
    (show Continuous (primU g) by unfold primU yy;fun_prop).continuousAt.tendsto.comp T
  have Y:Tendsto yy l (𝓝 (yy x)):=
    (show Continuous yy by unfold yy;fun_prop).continuousAt.tendsto.comp T
  have E12:Tendsto (ge12 g G ε) l (𝓝 (gb12 g G ε z)):=by
    unfold ge12 gb12
    rw [U]
    exact (((B (wpow 1)).const_mul (besselA c+besselB c)).add (B (aData c C)) |>.sub
      (S.mul (B (wpow 2)))).const_mul (ε^2)
  have E13:Tendsto (ge13 g ε) l (𝓝 (gb13 g ε z)):=by
    unfold ge13 gb13
    rw [U]
    exact (P.sub ((B (wpow 2)).const_mul 2)).const_mul _
  have E14:Tendsto (ge14 g G ε) l (𝓝 (gb14 g G ε z)):=by
    unfold ge14 gb14
    rw [U]
    exact E12.neg.add ((((B (bData c C)).add (Q.const_mul (besselA c))).sub (S.mul Y)).const_mul _)
  have E24:Tendsto (ge24 g G ε) l (𝓝 (gb24 g G ε z)):=by
    unfold ge24 gb24
    rw [U]
    exact (((Y.const_mul ((besselA c)^2)).add (B (cData c C))).add
      (S.mul (((B (wpow 1)).const_mul (besselB c-besselA c)).add (B (dData c C))))).const_mul _
  have E34:Tendsto (ge34 g G ε) l (𝓝 (gb34 g G ε z)):=by
    unfold ge34 gb34
    rw [U]
    exact (E14.const_mul 2).add (S.mul E13)
  exact ⟨E12,E13,E14,E24,E34⟩

theorem gammaMu_upperBanks(g x:ℝ)(G:0<g)(X:|x|<2*g)(ε:ℂ):
    let z:=upperRoot g x
    Tendsto (ge12 g G ε) (𝓝[upperSide] (x:ℂ)) (𝓝 (gb12 g G ε z)) ∧
    Tendsto (ge13 g ε) (𝓝[upperSide] (x:ℂ)) (𝓝 (gb13 g ε z)) ∧
    Tendsto (ge14 g G ε) (𝓝[upperSide] (x:ℂ)) (𝓝 (gb14 g G ε z)) ∧
    Tendsto (ge24 g G ε) (𝓝[upperSide] (x:ℂ)) (𝓝 (gb24 g G ε z)) ∧
    Tendsto (ge34 g G ε) (𝓝[upperSide] (x:ℂ)) (𝓝 (gb34 g G ε z)):=
  ge_bank_generic g G ε _ _ _ (upperRoot_map g x G X)
    nhdsWithin_le_nhds (fun d=>gammaBoundary_upper g x G X d)

theorem gammaMu_lowerBanks(g x:ℝ)(G:0<g)(X:|x|<2*g)(ε:ℂ):
    let z:=(upperRoot g x)⁻¹
    Tendsto (ge12 g G ε) (𝓝[lowerSide] (x:ℂ)) (𝓝 (gb12 g G ε z)) ∧
    Tendsto (ge13 g ε) (𝓝[lowerSide] (x:ℂ)) (𝓝 (gb13 g ε z)) ∧
    Tendsto (ge14 g G ε) (𝓝[lowerSide] (x:ℂ)) (𝓝 (gb14 g G ε z)) ∧
    Tendsto (ge24 g G ε) (𝓝[lowerSide] (x:ℂ)) (𝓝 (gb24 g G ε z)) ∧
    Tendsto (ge34 g G ε) (𝓝[lowerSide] (x:ℂ)) (𝓝 (gb34 g G ε z)):=by
  have U:uniformU g (upperRoot g x)⁻¹=(x:ℂ):=by
    rw [xy_same_u]
    exact upperRoot_map g x G X
  exact ge_bank_generic g G ε (upperRoot g x)⁻¹ (x:ℂ) _ U
    nhdsWithin_le_nhds (fun d=>gammaBoundary_lower g x G X d)

#print axioms gammaMu_upperBanks
#print axioms gammaMu_lowerBanks
end AdS5CFT4.Perturbative.QSC.NLOLaurent
