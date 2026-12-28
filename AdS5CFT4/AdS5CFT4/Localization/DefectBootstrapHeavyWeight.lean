import AdS5CFT4.Localization.DefectBootstrapMeasuredWeakGap
/-! The actual second integrated sum-rule retains a strictly positive
heavier-state weight as g→0. Its value follows from the new simple
pole residue, the independently measured weak source functions and
the selected lowest dimension perturbation (external QSC input).
It does not require a termwise limit of the excited spectrum. -/
noncomputable section
open Real Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.DefectBPS
open DefectBootstrap
open CurvatureNotebookBessel (realCurvature actual_real_weak)

lemma measured_lowest_weight(δ a:ℝ→ℝ)
    (D:Tendsto (fun g=>(δ g-1)/g^2) W0 (𝓝 4))
    (P:∀ᶠg in W0,1<δ g)
    (A:Tendsto (fun g=>a g/g^2) W0 (𝓝 2)):
    Tendsto (fun g=>a g*I2 (δ g)) W0 (𝓝 (simpleResidue/2)):=by
  have L:=actual_simple_threshold.comp (Δ_within_one δ D P)
  have E: (2:ℝ)/4*simpleResidue=simpleResidue/2:=by ring
  have R: Tendsto (fun g=>(a g/g^2)/((δ g-1)/g^2)*((δ g-1)*I2 (δ g))) W0 (𝓝 (simpleResidue/2)):=by
    have V:=(A.div D (by norm_num)).mul L
    rw [E] at V
    exact V
  apply R.congr'
  filter_upwards [P,self_mem_nhdsWithin] with g D G
  have X:0<g:=G
  field_simp [X.ne',show δ g-1≠0 by linarith]
  <;>ring

def heavyWeight(δ a:ℝ→ℕ→ℝ)(g:ℝ):ℝ:=∑'i:ℕ,a g (i+1)*I2 (δ g (i+1))

theorem physical_measured_heavy_weight(δ a:ℝ→ℕ→ℝ)
    (D:Tendsto (fun g=>(δ g 0-1)/g^2) W0 (𝓝 4)){d:ℝ}(d0:1<d)
    (H:∀ᶠ g in W0,
      (∀i,1<δ g i) ∧ (∀i,0≤a g i) ∧ δ g 0<d ∧
      (∀i,0<a g (i+1)→d ≤ δ g (i+1)) ∧
      Summable (fun i=>a g i*(-I1 (δ g i))) ∧
      Summable (fun i=>a g i*I2 (δ g i)) ∧
      rhs1 (Bexact g) (realCurvature g) (Fexact g)=spectral1 (δ g) (a g) ∧
      rhs2 (Bexact g) (realCurvature g) (Fexact g)= -spectral2 (δ g) (a g)):
    Tendsto (heavyWeight δ a) W0 (𝓝 (10*Real.log 2-83/12)):=by
  have P:∀ᶠg in W0,1<δ g 0:=H.mono (fun _ J=>J.1 0)
  have A:=physical_measured_lightest δ a D d0 H
  have L:=measured_lowest_weight (fun g=>δ g 0) (fun g=>a g 0) D P A
  have Z: Tendsto (fun g=>spectral2 (δ g) (a g)) W0 (𝓝 (1/6:ℝ)):=by
    have V:=(RHS2_weak realCurvature actual_real_weak).neg
    norm_num at V
    apply V.congr'
    filter_upwards [H] with g H
    rw [H.2.2.2.2.2.2.2,neg_neg]
  have E:1/6-simpleResidue/2=10*Real.log 2-83/12:=by
    rw [actual_residue_exact]
    ring
  have V:=Z.sub L
  rw [E] at V
  apply V.congr'
  filter_upwards [H] with g H
  rcases H with ⟨D,A,G0,G1,S1,S2,H1,H2⟩
  have Q:=S2.sum_add_tsum_nat_add 1
  change spectral2 (δ g) (a g)-a g 0*I2 (δ g 0)=heavyWeight δ a g
  simp only [sum_range_one] at Q
  change a g 0*I2 (δ g 0)+heavyWeight δ a g=spectral2 (δ g) (a g) at Q
  linarith only [Q]

theorem genuine_positive_heavy_weight:0<10*Real.log 2-83/12:=by
  linarith [Real.log_two_gt_d9]

#print axioms physical_measured_heavy_weight
#print axioms genuine_positive_heavy_weight
end AdS5CFT4.Localization.DefectBPS
