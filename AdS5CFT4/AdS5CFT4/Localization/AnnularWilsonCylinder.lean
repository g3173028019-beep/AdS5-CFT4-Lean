import AdS5CFT4.Localization.AnnularWilsonTail
/-! # Genuine planar connected limit at fixed nonnegative Wilson sources
First take the rank limit of a fixed polynomial cutoff; the true
uniform exponential tail then permits this cutoff to tend to infinity.
The limiting positive cylinder coefficient exists without any assertion
about a separated-loop classical annulus or string-loop expansion. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular

def cylinderPartial(D:ℕ)(u v:ℝ):ℝ:=
    ∑k∈range D,((k:ℝ)+1)*(polynomialLaurent D (expCoeff u)).coeff (k+1:ℕ)*
      (polynomialLaurent D (expCoeff v)).coeff (k+1:ℕ)

theorem partial_rank_limit(D:ℕ)(u v:ℝ):
    Tendsto (fun n:ℕ↦partialWilson n D u v) atTop (𝓝 (cylinderPartial D u v)):=
  polynomial_annular_limit D (expCoeff u) (expCoeff v)

theorem cylinder_monotone{u v:ℝ}(U:0≤u)(V:0≤v):Monotone (fun D:ℕ↦cylinderPartial D u v):=by
  intro K D H
  exact le_of_tendsto_of_tendsto' (partial_rank_limit K u v) (partial_rank_limit D u v)
    (fun n↦partial_monotone n U V H)

theorem cylinder_bound(D:ℕ){u v:ℝ}(U:0≤u)(V:0≤v):
    cylinderPartial D u v≤tailCap u v:=by
  apply le_of_tendsto_of_tendsto' (partial_rank_limit D u v) tendsto_const_nhds
  intro n
  have A:partialWilson n D u v≤wilsonConnected n u v:=sub_nonneg.mp (fixed_tail n D U V).1
  have B:=uniform_wilson_tail n 0 U V
  have E:partialWilson n 0 u v=0:=by rw [partial_sum];simp
  rw [E,sub_zero,pow_zero,inv_one,one_mul] at B
  exact A.trans B.2

def cylinderLimit(u v:ℝ):ℝ:=⨆D:ℕ,cylinderPartial D u v

theorem cylinder_partial_tendsto{u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (fun D:ℕ↦cylinderPartial D u v) atTop (𝓝 (cylinderLimit u v)):=by
  exact tendsto_atTop_ciSup (cylinder_monotone U V) ⟨tailCap u v,fun x ⟨D,E⟩↦E ▸ cylinder_bound D U V⟩

theorem tail_tends(u v:ℝ):
    Tendsto (fun K:ℕ↦((2:ℝ)^K)⁻¹*tailCap u v) atTop (𝓝 0):=by
  have T: Tendsto (fun K:ℕ↦((2:ℝ)⁻¹)^K) atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [inv_pow,zero_mul] using T.mul_const (tailCap u v)

theorem actual_wilson_cylinder{u v:ℝ}(U:0≤u)(V:0≤v):
    Tendsto (fun n:ℕ↦wilsonConnected n u v) atTop (𝓝 (cylinderLimit u v)):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  have P:=Metric.tendsto_nhds.mp (cylinder_partial_tendsto U V) (ε/3) (by positivity)
  have Q:=Metric.tendsto_nhds.mp (tail_tends u v) (ε/3) (by positivity)
  obtain ⟨K,PK,QK⟩:=(P.and Q).exists
  rw [Real.dist_eq] at PK QK
  have R:=Metric.tendsto_nhds.mp (partial_rank_limit K u v) (ε/3) (by positivity)
  filter_upwards [R] with n H
  rw [Real.dist_eq] at H ⊢
  have A:=uniform_wilson_tail n K U V
  have B:=abs_lt.mp H
  have C:=abs_lt.mp PK
  have D:=abs_lt.mp QK
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms actual_wilson_cylinder
end AdS5CFT4.Localization.Annular
