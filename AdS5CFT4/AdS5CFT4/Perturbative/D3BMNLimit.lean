import AdS5CFT4.Perturbative.PenroseGlobalFrame

/-! # An iterated limit of the full D3 bilinear metric is the BMN plane wave

This works on the explicit Poincaré/global overlap. First blow into the
near-horizon region at each fixed L; then take L=1/e→∞ along the null orbit.
No interchange of limits, nonperturbative duality statement or five-form
limit is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Penrose
open AdS5CFT4.Moduli Filter
open scoped Topology
set_option linter.unusedSimpArgs false

structure ThroatData where
  z : ℝ
  v : Four
  w : Four
  a : ℝ
  b : ℝ
  ω : FiveSphere
  u : D3Transverse
  V : D3Transverse

def throatData (t ψ ρ θ : ℝ) (n k : Four) (hk : d4 k k=1) (v w : GlobalVel) : ThroatData :=
  let X := globalPoint t ρ n
  let A := globalV t ρ n v
  let B := globalV t ρ n w
  ⟨backZ X,backDX X A,backDX X B,backDZ X A,backDZ X B,
    inSphere ψ θ k hk,sphereV ψ θ k v,sphereV ψ θ k w⟩

def ThroatData.throat (D : ThroatData) (L : ℝ) :=
  productThroatMetric L D.z D.v D.w D.a D.b D.u D.V

theorem actual_chart_metric (L t ψ ρ θ : ℝ) (n k : Four) (v w : GlobalVel)
    (hn : d4 n n=1) (hk : d4 k k=1) (ha : d4 n v.dn=0) (hb : d4 n w.dn=0)
    (hc : d4 k v.dk=0) (hd : d4 k w.dk=0) (hp : 0 < (globalPoint t ρ n).P) :
    (throatData t ψ ρ θ n k hk v w).throat L = global L ρ θ v w := by
  have H := poincare_pullback hp (globalPoint_quadric t ρ n hn)
    (globalV_tangent t ρ n v hn ha) (globalV_tangent t ρ n w hn hb)
  have G := globalV_metric t ρ n v w hn ha hb
  have S := sphereV_metric ψ θ k v w hk hc hd
  simp only [ThroatData.throat,throatData,productThroatMetric,global]
  rw [S]
  linear_combination L^2*(G-H)

def ThroatData.radialV (D : ThroatData) (L h : ℝ) (u : D3Transverse) :=
  radialAngularTangent (L^2/D.z) ((-L^2/D.z^2)*h) D.ω u

/-- Full string-frame D3 metric, not the additive-constant-dropped harmonic function. -/
def ThroatData.flatD3 (D : ThroatData) (L δ : ℝ) : ℝ :=
  d3MetricPair (1+L^4/(δ*(L^2/D.z))^4) (δ⁻¹ • D.v) (δ⁻¹ • D.w)
    (δ • D.radialV L D.a D.u) (δ • D.radialV L D.b D.V)

theorem ThroatData.full_D3_limit (D : ThroatData) {L : ℝ} (hL : 0<L)
    (hz : 0<D.z) (hu : sphereTangent D.ω D.u) (hV : sphereTangent D.ω D.V) :
    Tendsto (D.flatD3 L) (𝓝[>] 0) (𝓝 (D.throat L)) := by
  have H := actual_D3_near_horizon_limit (L := L) (r := L^2/D.z) hL (by positivity)
    D.v D.w (D.radialV L D.a D.u) (D.radialV L D.b D.V)
  unfold ThroatData.radialV at H
  rwa [D3_throat_is_AdS5_times_S5 hL hz D.v D.w D.a D.b D.ω D.u D.V hu hV] at H

theorem global_patch_near (s q r : ℝ) (n : Four) (hs : 0 < Real.cos s) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < (globalPoint (s+e^2*q/2) (e*r) n).P := by
  let f (e : ℝ) := Real.cosh (e*r)*Real.cos (s+e^2*q/2)+Real.sinh (e*r)*n 0
  have h : ContinuousAt f 0 := by unfold f; fun_prop
  have z : f 0=Real.cos s := by simp [f]
  have h0 : 0<f 0 := by rwa [z]
  have h' : ∀ᶠ e in 𝓝 (0:ℝ), 0<f e := h.eventually (eventually_gt_nhds h0)
  filter_upwards [h'.filter_mono nhdsWithin_le_nhds] with e he
  simpa [f,globalPoint,hyperFrame,sixAmb,turnA,rvec] using he

def penroseD3 (s q r y : ℝ) (n k : Four) (hk : d4 k k=1) (v w : Vel) (e δ : ℝ) : ℝ :=
  (throatData (s+e^2*q/2) (s-e^2*q/2) (e*r) (e*y) n k hk (push e v) (push e w)).flatD3 e⁻¹ δ

/-- Two *ordered* geometric limits on an actual P>0 global patch give
the very same Brinkmann metric appearing in the string light-cone Hamiltonian. -/
theorem actual_D3_to_BMN (s q r y : ℝ) (n k : Four) (v w : Vel) (hs : 0<Real.cos s)
    (hn : d4 n n=1) (hk : d4 k k=1) (ha : d4 n v.dn=0) (hb : d4 n w.dn=0)
    (hc : d4 k v.dk=0) (hd : d4 k w.dk=0) :
    Tendsto (fun e : ℝ => limUnder (𝓝[>] (0:ℝ)) (penroseD3 s q r y n k hk v w e)) (𝓝[>] 0)
      (𝓝 (PPWave.metric (transverse r y n k) (tangent r y n k v) (tangent r y n k w))) := by
  apply (global_to_ppwave r y n k v w hn hk ha hb hc hd).congr'
  filter_upwards [self_mem_nhdsWithin,global_patch_near s q r n hs] with e he hpatch
  have he' : 0<e := he
  let t := s+e^2*q/2
  let ψ := s-e^2*q/2
  let D := throatData t ψ (e*r) (e*y) n k hk (push e v) (push e w)
  have hz : 0<D.z := by dsimp [D,throatData,backZ]; positivity
  have hh := D.full_D3_limit (inv_pos.mpr he') hz
    (sphereV_tangent ψ (e*y) k (push e v) hk hc) (sphereV_tangent ψ (e*y) k (push e w) hk hd)
  calc
    global e⁻¹ (e*r) (e*y) (push e v) (push e w)
      = D.throat e⁻¹ := (actual_chart_metric _ _ _ _ _ n k (push e v) (push e w)
        hn hk ha hb hc hd hpatch).symm
    _ = _ := hh.limUnder_eq.symm

end AdS5CFT4.Perturbative.Penrose
#print axioms AdS5CFT4.Perturbative.Penrose.actual_chart_metric
#print axioms AdS5CFT4.Perturbative.Penrose.actual_D3_to_BMN
