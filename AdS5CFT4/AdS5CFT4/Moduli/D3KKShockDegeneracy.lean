import AdS5CFT4.Moduli.D3KKShockSeries
import AdS5CFT4.Protected.TenGreenZonalTrace
/-! True coincident S5 projector multiplicity, reusing the independent
all-degree measured zonal identity, including degrees zero and one.
The actual shock squared mass is different from the vacuum Green
spectrum; only the angular projector is common. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open scoped BigOperators
open AdS5CFT4.Protected.TenGreen.Zonal

theorem measured_diagonal(s:AdS5CFT4.Protected.RoundFive.S)(l:ℕ):
    (projector s s l).re=multiplicity l/Real.pi^3:=by
  rw [actual_diagonal]
  have E:(((l:ℂ)+1)*((l:ℂ)+2)^2*((l:ℂ)+3)/(12*(Real.pi:ℂ)^3))=
      ((multiplicity l/Real.pi^3:ℝ):ℂ):=by
    unfold multiplicity
    push_cast
    ring
  rw [E,Complex.ofReal_re]

theorem measured_series(s:AdS5CFT4.Protected.RoundFive.S){r:ℝ}(rp:0<r):
    Summable (fun l:ℕ=>(projector s s l).re*AdS5CFT4.Gauge.Chaos.yukawa (massHat l) r) ∧
    (∑'l:ℕ,(projector s s l).re*AdS5CFT4.Gauge.Chaos.yukawa (massHat l) r)=total r/(4*Real.pi^4*r):=by
  have E(l:ℕ):(projector s s l).re*AdS5CFT4.Gauge.Chaos.yukawa (massHat l) r=
      (1/(4*Real.pi^4*r))*term l r:=by
    rw [measured_diagonal]
    unfold term AdS5CFT4.Gauge.Chaos.yukawa
    field_simp [Real.pi_ne_zero,rp.ne'] <;>ring
  simp_rw [E]
  refine ⟨(sum_exists rp).mul_left _,?_⟩
  rw [tsum_mul_left]
  unfold total
  ring

#print axioms measured_diagonal
#print axioms measured_series
end AdS5CFT4.Moduli.KKShock
