import AdS5CFT4.Localization.DefectBootstrapThresholdRatio
import AdS5CFT4.Localization.DefectBootstrapResidueLog
import AdS5CFT4.Localization.DefectBootstrapWeakSqueeze
import AdS5CFT4.Localization.CurvatureActualReal
/-! A necessary weak-coupling spectral restriction using all three
actual source functions B, F and the real notebook-normalized
curvature C_NB. No external weak-curvature coefficient is assumed.
The physical identification of C_NB with the QSC observable and the
two original integrated Ward identities, OPE positivity and absolute
summability remain explicit CFT inputs. No QSC dimension assumed for
the gap restriction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBPS
open DefectBootstrap
open CurvatureNotebookBessel (realCurvature actual_real_weak)

def measuredRatio(g:ℝ):ℝ:=rhs1 (Bexact g) (realCurvature g) (Fexact g)/
  (-rhs2 (Bexact g) (realCurvature g) (Fexact g))

theorem actual_measured_ratio_weak:
    Tendsto (fun g=>g^2*measuredRatio g) W0 (𝓝 (3/4:ℝ)):=by
  have B:=RHS1_weak realCurvature actual_real_weak
  have F:=RHS2_weak realCurvature actual_real_weak
  have L:=B.div F.neg (by norm_num)
  norm_num at L
  apply L.congr
  intro g
  change (g^2*rhs1 (Bexact g) (realCurvature g) (Fexact g))/(-rhs2 (Bexact g) (realCurvature g) (Fexact g))=g^2*measuredRatio g
  unfold measuredRatio
  ring

theorem physical_measured_weak_gap (δ a:ℝ→ℕ→ℝ)(d:ℝ→ℝ)
    (H:∀ᶠg in W0,
      (∀i,1<δ g i) ∧ (∀i,0≤a g i) ∧ (∃i,0<a g i) ∧
      1<d g ∧ (∀i,0<a g i→d g≤δ g i) ∧
      Summable (fun i=>a g i*(-I1 (δ g i))) ∧
      Summable (fun i=>a g i*I2 (δ g i)) ∧
      rhs1 (Bexact g) (realCurvature g) (Fexact g)=spectral1 (δ g) (a g) ∧
      rhs2 (Bexact g) (realCurvature g) (Fexact g)= -spectral2 (δ g) (a g))
    {ε:ℝ}(E:0<ε):
    ∀ᶠg in W0,(d g-1)/g^2<4/(3*(85/6-20*Real.log 2))+ε:=by
  have W:∀ᶠg in W0,1<d g ∧ measuredRatio g≤blockRatio (d g):=by
    filter_upwards [H] with g H
    rcases H with ⟨D,A,P,D0,G,S1,S2,H1,H2⟩
    exact ⟨D0,(physical_gap_constraint _ _ D A S1 S2 P D0 G H1 H2).2⟩
  have Q:=weak_necessary_gap d measuredRatio actual_measured_ratio_weak W E
  simpa only [actual_residue_exact] using Q

/-- Independent measured C source now supplies the weak curvature input
of the earlier two-constraint squeezing theorem; the selected Δ₀
perturbation and heavier spectral gap are still physical inputs. -/
theorem physical_measured_lightest(δ a:ℝ→ℕ→ℝ)
    (D:Tendsto (fun g=>(δ g 0-1)/g^2) W0 (𝓝 4)){d:ℝ}(d0:1<d)
    (H:∀ᶠ g in W0,
      (∀i,1<δ g i) ∧ (∀i,0≤a g i) ∧ δ g 0<d ∧
      (∀i,0<a g (i+1)→d ≤ δ g (i+1)) ∧
      Summable (fun i=>a g i*(-I1 (δ g i))) ∧
      Summable (fun i=>a g i*I2 (δ g i)) ∧
      rhs1 (Bexact g) (realCurvature g) (Fexact g)=spectral1 (δ g) (a g) ∧
      rhs2 (Bexact g) (realCurvature g) (Fexact g)= -spectral2 (δ g) (a g)):
    Tendsto (fun g=>a g 0/g^2) W0 (𝓝 2):=
  actual_weak_lightest δ a realCurvature D actual_real_weak d0 H

#print axioms actual_measured_ratio_weak
#print axioms physical_measured_weak_gap
#print axioms physical_measured_lightest
end AdS5CFT4.Localization.DefectBPS
