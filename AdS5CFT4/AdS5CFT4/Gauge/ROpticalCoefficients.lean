import AdS5CFT4.Gauge.ROpticalGaussSum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Genuine convergent radial jets of the physical ingoing series
The telescoping products converge. Their first and second weighted
coefficient sequences remain bounded (the second has a finite limit).
Consequently their scalar power series have radius at least one, and
termwise derivatives in the open disk follow from Mathlib rather than
from a formal manipulation at the ultraviolet logarithm. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set
open FormalMultilinearSeries
open scoped Topology BigOperators ENNReal

def derivC (c:ℕ→ℂ) (n:ℕ):=((n:ℂ)+1)*c (n+1)
def wave (c:ℕ→ℂ) (y:ℂ):=∑'n,c n*y^n
def bd (c:ℕ→ℂ):Prop:=∃M:ℝ,∀n,‖c n‖≤M
theorem bounded_jet {c:ℕ→ℂ} {v:ℂ} (t:Tendsto c atTop (𝓝 v)):bd c:=by
  obtain ⟨M,e⟩:=(Metric.isBounded_range_of_tendsto c t).exists_norm_le
  exact ⟨M,fun n=>e _ ⟨n,rfl⟩⟩
theorem disk {c:ℕ→ℂ} (B:bd c):1≤(ofScalars ℂ c).radius:=by
  obtain ⟨M,e⟩:=B
  apply (ofScalars ℂ c).le_radius_of_bound M (r:=1)
  intro n;simpa [ofScalars_norm] using e n
private theorem on_disk {y:ℂ} (h:‖y‖<1):‖y‖ₑ<1:=by rw [←ofReal_norm,←ENNReal.ofReal_one];exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨h,by norm_num⟩
theorem wave_sum {c:ℕ→ℂ} (B:bd c) {y:ℂ} (h:‖y‖<1):Summable (fun n=>c n*y^n):=by
  have hd:‖y‖ₑ<(ofScalars ℂ c).radius:=(on_disk h).trans_le (disk B)
  have q:=(ofScalars ℂ c).summable (x:=y) (mem_eball_zero_iff.mpr hd)
  simpa only [ofScalars_apply_eq,smul_eq_mul] using q
theorem wave_der {c:ℕ→ℂ} (B:bd c) {y:ℂ} (h:‖y‖<1):HasDerivAt (wave c) (wave (derivC c) y) y:=by
  have d:=(ofScalars ℂ c).hasDerivAt_sum (x:=y) ((on_disk h).trans_le (disk B))
  have eq:(ofScalars ℂ c).sum=wave c:=by funext z;exact ofScalars_sum_eq c z
  rw [eq] at d;apply d.congr_deriv;unfold wave
  apply tsum_congr;intro n;simp [coeff_ofScalars,derivC,nsmul_eq_mul,smul_eq_mul];ring

theorem term_step {a b:ℂ} (hc:clear (1+a+b)) (n:ℕ):
    (1+a+b+(n:ℂ))*derivC (term a b) n=(a+n)*(b+n)*term a b n ∧
    derivC (term a b) n= a*b*prodRatio a b n/(1+a+b+n):=by
  have cz:=rn hc n
  have nz:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  have f:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have d:1+a+b+(n:ℂ)≠0:=fun e=>hc n (eq_neg_of_add_eq_zero_left e)
  constructor
  · unfold derivC term;rw [rise_succ a,rise_succ b,rise_succ (1+a+b),Nat.factorial_succ];push_cast;field_simp [cz,nz,f,d]
  · unfold derivC term prodRatio;rw [rise_first a,rise_first b,rise_succ (1+a+b),rise_one,Nat.factorial_succ];push_cast;field_simp [cz,nz,f,d]

theorem coefficients_bounded {a b:ℂ} (ha:clear (1+a)) (hb:clear (1+b)) (hc:clear (1+a+b)):
    bd (term a b) ∧ bd (derivC (term a b)) ∧ bd (derivC (derivC (term a b))):=by
  let c:=1+a+b
  let t:=prodRatio a b
  let g:=term a b
  let S:=connection a b
  have pt:Tendsto t atTop (𝓝 S):=by
    have k:=(tendsto_add_atTop_iff_nat 1).mpr (partial_limit ha hb hc)
    simpa only [finite_sum a b hc] using k
  have p1:Tendsto (fun n:ℕ=>t (n+1)) atTop (𝓝 S):=(tendsto_add_atTop_iff_nat 1).mpr pt
  have r:Tendsto (fun n:ℕ=>(1:ℂ)/(c+n)) atTop (𝓝 0):=by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (1:ℂ) c (0:ℂ) (d:=1) one_ne_zero
  have r1:Tendsto (fun n:ℕ=>((n:ℂ)+1)/(c+((n:ℂ)+1))) atTop (𝓝 1):=by
    simpa only [one_mul,div_one,add_assoc,add_comm (1:ℂ)] using
      tendsto_add_mul_div_add_mul_atTop_nhds (1:ℂ) (c+1) (1:ℂ) (d:=1) one_ne_zero
  have d:Tendsto (derivC g) atTop (𝓝 0):=by
    have E:=(pt.const_mul (a*b)).mul r;rw [mul_zero] at E;apply E.congr'
    filter_upwards with n;rw [(term_step hc n).2];change a*b*t n*(1/(c+n))=a*b*t n/(c+n);ring
  have dd:Tendsto (derivC (derivC g)) atTop (𝓝 (a*b*S)):=by
    have E:=(p1.const_mul (a*b)).mul r1;rw [mul_one] at E;apply E.congr';filter_upwards with n
    change a*b*t (n+1)*(((n:ℂ)+1)/(c+((n:ℂ)+1)))=((n:ℂ)+1)*derivC (term a b) (n+1)
    rw [(term_step hc _).2];push_cast;change _=((n:ℂ)+1)*(a*b*t (n+1)/(c+((n:ℂ)+1)));ring
  have term0:Tendsto g atTop (𝓝 0):=by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have e:=p1.sub pt;simp only [sub_self] at e;apply e.congr'
    filter_upwards with n
    have G:=finite_sum a b hc (n+1);rw [Finset.sum_range_succ,finite_sum a b hc n] at G
    change t (n+1)-t n=g (n+1);change t n+g (n+1)=t (n+1) at G;linear_combination -G
  exact ⟨bounded_jet term0,bounded_jet d,bounded_jet dd⟩
#print axioms wave_der
#print axioms coefficients_bounded
end AdS5CFT4.Gauge.ROptics.Source
