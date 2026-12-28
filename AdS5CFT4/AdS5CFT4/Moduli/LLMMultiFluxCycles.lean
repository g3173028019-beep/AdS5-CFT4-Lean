import AdS5CFT4.Moduli.LLMMultiFluxIntegral
import AdS5CFT4.Moduli.D3GlobalProfile
/-! Physical five-form periods for every occupied finite band and
every bounded white gap in a single multi-ring LLM geometry. The
chosen cycles are the interval times plane angular circle times
the respective round S³ modulo the collapsing fiber. This does not
assert a complete basis of the topology's homology. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Filter MeasureTheory Finset
open scoped Topology Interval BigOperators
variable {ι:Type*}[DecidableEq ι]

theorem black_no_edges (B:Bands ι){i:ι}(hi:i∈B.I){r:ℝ}(rr:r∈Ioo (B.a i) (B.b i)):
    ∀j∈B.I,(B.a j=0 ∨ r≠B.a j) ∧ r≠B.b j:=by
  intro j hj
  by_cases e:j=i
  · subst j;exact ⟨.inr rr.1.ne',rr.2.ne⟩
  · rcases outside_other B hi hj e rr.1.le rr.2.le with l|u
    · exact ⟨.inr l.ne,(l.trans (B.positive j hj).2).ne⟩
    · exact ⟨.inr ((B.positive j hj).2.trans u).ne',u.ne'⟩

def blackCycle(B:Bands ι)(i:ι)(hi:i∈B.I):Cycle B where
  lo:=B.a i
  hi:=B.b i
  e:=1
  lo_nonneg:=(B.positive i hi).1
  ordered:=(B.positive i hi).2
  sign:=Or.inl rfl
  lo_edge:=by
    rcases (B.positive i hi).1.eq_or_lt with e|p
    · exact .inl e.symm
    · exact .inr ⟨i,hi,.inl ⟨rfl,p⟩⟩
  hi_edge:=⟨i,hi,.inr rfl⟩
  region:=by intro r h;simpa [neg_div] using total_inside B hi h.1 h.2
  interior:=fun _ rr=>black_no_edges B hi rr

/-- A finite white gap is delimited by genuine color interfaces (or
the plane axis), with no black band intersecting its open interior.
The unbounded exterior white component is not a compact cycle. -/
structure Gap(B:Bands ι) where
  lo:ℝ
  hi:ℝ
  lo_nonneg:0≤lo
  ordered:lo<hi
  lo_edge:lo=0 ∨ (∃i∈B.I,lo=B.b i)
  hi_edge:∃i∈B.I,hi=B.a i
  empty:∀r∈Ioo lo hi,∀i∈B.I,r<B.a i ∨ B.b i<r

def whiteCycle(B:Bands ι)(G:Gap B):Cycle B where
  lo:=G.lo
  hi:=G.hi
  e:= -1
  lo_nonneg:=G.lo_nonneg
  ordered:=G.ordered
  sign:=Or.inr rfl
  lo_edge:=by
    rcases G.lo_edge with h|⟨i,hi,h⟩
    · exact .inl h
    · exact .inr ⟨i,hi,.inr h⟩
  hi_edge:=by
    obtain ⟨i,hi,h⟩:=G.hi_edge
    exact ⟨i,hi,.inl ⟨h,G.lo_nonneg.trans_lt G.ordered⟩⟩
  region:=by
    intro r hr
    rw [total_outside B (G.lo_nonneg.trans hr.1.le) (G.empty r hr)]
    norm_num
  interior:=by
    intro r hr i hi
    rcases G.empty r hr i hi with l|u
    · exact ⟨.inr l.ne,(l.trans (B.positive i hi).2).ne⟩
    · exact ⟨.inr ((B.positive i hi).2.trans u).ne',u.ne'⟩

/-- RR normalization 4/g_s is the standard physical normalization,
independently calibrated on the actual D3 five-form flux. -/
def measuredPeriod(B:Bands ι)(C:Cycle B)(gs y:ℝ):ℝ:=
  (4/gs)*(∫t:ℝ in 0..2*π,(1:ℝ))*Global.area3.real univ*
    (∫r in C.lo..C.hi,polar B C.e y r)

def measuredArea(B:Bands ι)(C:Cycle B):ℝ:=∫w in annulus C.lo C.hi,(1:ℝ)

theorem measured_area_exact (B:Bands ι)(C:Cycle B):
    measuredArea B C=π*(C.hi^2-C.lo^2):=by
  have h:=annulus_radial (fun _=>(1:ℝ)) C.lo_nonneg C.ordered.le
  change measuredArea B C=_ at h
  simp only [mul_one,integral_id] at h
  rw [h]
  ring

theorem physical_period (B:Bands ι)(C:Cycle B)(gs:ℝ):
    Tendsto (measuredPeriod B C gs) (𝓝[>] 0) (𝓝 ((4*π^2/gs)*measuredArea B C)):=by
  unfold measuredPeriod
  rw [Global.unit3_area,measured_area_exact B C]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  convert (total_flux_limit B C).const_mul (4/gs*(2*π)*(2*π^2)) using 1
  congr 1
  ring

/-- Integer RR flux quantization input: the geometric area per
occupied or missing fermionic level is 2πδ, δ=2πg_s α′². No
supposition that each annulus can be treated as an isolated droplet. -/
theorem quantization_iff (B:Bands ι)(C:Cycle B){gs:ℝ}(gsp:0<gs)(α:ℝ)(N:ℕ):
    Tendsto (measuredPeriod B C gs) (𝓝[>] 0) (𝓝 ((2*π)^4*α^2*N)) ↔
      measuredArea B C=2*π*(2*π*gs*α^2)*N:=by
  have h:=physical_period B C gs
  have unit:(4*π^2/gs)*(2*π*(2*π*gs*α^2)*N)=(2*π)^4*α^2*N:=by field_simp;ring
  constructor
  · intro f
    have q:=tendsto_nhds_unique h f
    rw [←unit] at q
    exact mul_left_cancel₀ (by positivity) q
  · intro eq
    simpa only [eq,unit] using h

theorem quantized_levels (B:Bands ι)(C:Cycle B){gs α:ℝ}(gsp:0<gs)(ap:0<α)
    (K N:ℕ)(lo:C.lo=edge (2*π*gs*α^2) K)(hi:C.hi=edge (2*π*gs*α^2) (K+N)):
    Tendsto (measuredPeriod B C gs) (𝓝[>] 0) (𝓝 ((2*π)^4*α^2*N)):=by
  have pos:0<2*π*gs*α^2:=by positivity
  apply (quantization_iff B C gsp α N).mpr
  rw [measured_area_exact B C,lo,hi,edge_sq pos,edge_sq pos]
  push_cast
  ring

#print axioms blackCycle
#print axioms whiteCycle
#print axioms physical_period
#print axioms quantized_levels
end AdS5CFT4.Moduli.LLM.Flux.Multi
