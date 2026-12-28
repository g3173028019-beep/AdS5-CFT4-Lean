import AdS5CFT4.Moduli.D3Gegenbauer
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

/-! The six-dimensional D3 multipole expansion actually converges
throughout the exterior of the positions, not just in a formal Taylor
ring or a one-dimensional toy sector. The conjugate roots have modulus
equal to the source's transverse distance from the origin. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles
open Complex Real Finset
open scoped BigOperators
def seq2 (z:ℂ) (n:ℕ):ℂ := (n+1:ℂ)*z^n
theorem double_sum {z:ℂ} (hz:‖z‖<1):HasSum (seq2 z) (1/(1-z)^2) := by
  change HasSum (fun n:ℕ↦((n:ℂ)+1)*z^n) _
  simpa [Nat.choose_one_right] using hasSum_choose_mul_geometric_of_norm_lt_one 1 hz
theorem double_abs {z:ℂ} (hz:‖z‖<1):Summable fun n↦‖seq2 z n‖ := by
  have hr:‖‖z‖‖<1 := by simpa using hz
  have h:=(hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).summable
  have hn(n:ℕ):‖(n:ℂ)+1‖=(n+1:ℝ) := by rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast]; norm_cast
  simpa [seq2,norm_mul,norm_pow,Nat.choose_one_right,hn] using h

theorem convergent_roots {b c z w t:ℂ} (sum:z+w=2*b) (prod:z*w=c)
    (hz:‖z*t‖<1) (hw:‖w*t‖<1) :
    HasSum (fun n:ℕ↦gegen n b c*t^n) (1/(1-2*b*t+c*t^2)^2) := by
  have iz:=double_sum hz; have iw:=double_sum hw
  have dy := (summable_norm_sum_mul_antidiagonal_of_summable_norm (double_abs hz) (double_abs hw)).of_norm.hasSum
  have mul:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (double_abs hz) (double_abs hw)
  rw [←mul,iz.tsum_eq,iw.tsum_eq] at dy
  have denom:(1-z*t)*(1-w*t)=1-2*b*t+c*t^2 := by rw [←sum,←prod]; ring
  convert dy using 1
  · funext n; rw [roots_G n b c z w sum prod,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro kl hkl
    have n':kl.1+kl.2=n:=Finset.mem_antidiagonal.mp hkl
    rw [←n',pow_add]; simp only [seq2,mul_pow]; ring
  · rw [←denom,mul_pow,one_div,one_div,one_div,mul_inv_rev]; ring

def phase (b c:ℝ):ℂ := ⟨b,sqrt (c-b^2)⟩
theorem phase_properties {b r:ℝ} (hr:0≤r) (hb:|b|≤r) :
    phase b (r^2)+star (phase b (r^2))=2*(b:ℂ) ∧
    phase b (r^2)*star (phase b (r^2))=(r^2:ℝ) ∧ ‖phase b (r^2)‖=r := by
  have h : 0≤r^2-b^2 := by nlinarith [sq_abs b,mul_self_le_mul_self (abs_nonneg b) hb]
  have sq:=Real.sq_sqrt h
  have nr: Complex.normSq (phase b (r^2))=r^2 := by simp [phase,Complex.normSq_apply]; nlinarith
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext <;> simp [phase,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  · change (phase b (r^2))*starRingEnd ℂ (phase b (r^2))=((r^2:ℝ):ℂ)
    rw [Complex.mul_conj,nr]
  · apply (sq_eq_sq₀ (norm_nonneg _) hr).mp; rw [←Complex.normSq_eq_norm_sq,nr]

theorem single_Green_exterior (o:FiveSphere) (p:D3Transverse) {R:ℝ} (ext:‖p‖<R) :
    HasSum (fun n:ℕ↦gegen n (inner ℝ (o:D3Transverse) p:ℂ) (‖p‖^2:ℝ)*
       ((1/R:ℝ):ℂ)^n) ((R^4/‖R • (o:D3Transverse)-p‖^4:ℝ):ℂ) := by
  have rp:0<R:=(norm_nonneg p).trans_lt ext
  let b:=inner ℝ (o:D3Transverse) p
  let q:=phase b (‖p‖^2)
  have cs:|b|≤‖p‖ := by simpa [b,norm_eq_of_mem_sphere] using abs_real_inner_le_norm (o:D3Transverse) p
  obtain ⟨sm,pr,nr⟩:=phase_properties (norm_nonneg p) cs
  have mag:‖q*((1/R:ℝ):ℂ)‖<1 := by
    simp [q,norm_mul,nr,Real.norm_eq_abs,abs_of_pos rp,←div_eq_mul_inv,(div_lt_one rp).mpr ext]
  have cmag:‖star q*((1/R:ℝ):ℂ)‖<1 := by simpa [norm_mul] using mag
  have ht:=convergent_roots sm pr mag cmag
  have den:‖R • (o:D3Transverse)-p‖^2=R^2-2*R*b+‖p‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg rp.le,norm_eq_of_mem_sphere,real_inner_smul_left]
    dsimp [b]; ring
  convert ht using 1
  push_cast; norm_cast
  rw [show ‖R • (o:D3Transverse)-p‖^4=(‖R • (o:D3Transverse)-p‖^2)^2 by ring,den]
  rw [show 1-2*b*(1/R)+‖p‖^2*(1/R)^2=(R^2-2*R*b+‖p‖^2)/R^2 by field_simp <;> ring]
  simp only [div_pow,one_div,inv_div]; ring

#print axioms convergent_roots
#print axioms single_Green_exterior
end AdS5CFT4.Moduli.Multipoles
