import AdS5CFT4.SUSY.PenedonesContact
import AdS5CFT4.SUSY.WorldsheetNormalization

/-! # Matching the tree-level 2222 contact coefficients to the string world sheet
The two small parameters are independent: e controls the AdS flat-radius
limit and l controls the low energy string expansion. Equating their
limiting on-shell coefficients is the physical flat-space dictionary.
The three coefficient *equivalences* and the full input values on each
side are obtained here; finite-curvature lower-degree vertices are not
uniquely determined by this flat experiment. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.FlatLimit
open WorldContact Localization.IIBR4Constant

def reads (B:ℝ)(d:ℕ)(M:Shape)(s t u e:ℝ):=B*(flat d M s t u e).re
def agrees (f g:ℝ→ℝ):=∃ c:ℝ,Tendsto f punct (𝓝 c) ∧ Tendsto g punct (𝓝 c)

theorem same_coeff {f g:ℝ→ℝ}{a b:ℝ}(F:Tendsto f punct (𝓝 a))(G:Tendsto g punct (𝓝 b)):
    agrees f g ↔ a=b:=by
  constructor
  · rintro ⟨c,U,V⟩;exact (tendsto_nhds_unique F U).trans (tendsto_nhds_unique G V).symm
  · rintro rfl;exact ⟨a,F,G⟩

theorem read0 (B s t u:ℝ):Tendsto (reads B 0 contact0 s t u) punct (𝓝 (B/(32*120))):=by
  have E:reads B 0 contact0 s t u=(fun _↦B/(32*120)):=by funext e;unfold reads;rw [amplitude0];norm_num;ring
  rw [E];exact tendsto_const_nhds
theorem read2 (B s t u:ℝ):Tendsto (reads B 2 contact2 s t u) punct (𝓝 (B*(s^2+t^2+u^2)/(32*4*5040))):=by
  have H:=(Complex.continuous_re.tendsto _).comp (flat2 s t u)
  have E:(k2 s t u/(32*4*5040)).re=(s^2+t^2+u^2)/(32*4*5040):=by
    have eq:k2 s t u/(32*4*5040)=(((s^2+t^2+u^2)/(32*4*5040):ℝ):ℂ):=by unfold k2;push_cast;rfl
    rw [eq,Complex.ofReal_re]
  rw [E] at H;convert H.const_mul B using 1 <;> first | rfl | congr 1 <;> ring
theorem read3 (B s t u:ℝ):Tendsto (reads B 3 contact3 s t u) punct (𝓝 (B*(s*t*u)/(32*8*40320))):=by
  have H:=(Complex.continuous_re.tendsto _).comp (flat3 s t u)
  have E:(k3 s t u/(32*8*40320)).re=s*t*u/(32*8*40320):=by
    have eq:k3 s t u/(32*8*40320)=(((s*t*u)/(32*8*40320):ℝ):ℂ):=by unfold k3;push_cast;rfl
    rw [eq,Complex.ofReal_re]
  rw [E] at H;convert H.const_mul B using 1 <;> first | rfl | congr 1 <;> ring

theorem R4_iff (B:ℝ){s t u:ℝ}(K:s+t+u=0)(N:s*t*u≠0):
    agrees (reads B 0 contact0 s t u) (string3 s t u) ↔ B=120*zeta 3:=by
  rw [same_coeff (read0 ..) (w3 K N)];constructor <;> intro h <;> linarith
theorem D4_iff (B:ℝ){s t u:ℝ}(K:s+t+u=0)(N:s*t*u≠0):
    agrees (reads B 2 contact2 s t u) (string5 s t u) ↔ B=630*zeta 5:=by
  have nz:s≠0:=fun h↦N (by simp [h])
  have Z:0<s^2+t^2+u^2:=by nlinarith only [sq_pos_of_ne_zero nz,sq_nonneg t,sq_nonneg u]
  rw [same_coeff (read2 ..) (w5 K N)]
  constructor
  · intro h;apply (mul_right_cancel₀ Z.ne');linear_combination 645120*h
  · rintro rfl;ring
theorem D6_iff (B:ℝ){s t u:ℝ}(K:s+t+u=0)(N:s*t*u≠0):
    agrees (reads B 3 contact3 s t u) (string6 s t u) ↔ B=5040*(zeta 3)^2:=by
  rw [same_coeff (read3 ..) (w6 K N)]
  constructor
  · intro h;apply (mul_right_cancel₀ N);linear_combination 10321920*h
  · rintro rfl;ring

#print axioms R4_iff
#print axioms D4_iff
#print axioms D6_iff
end AdS5CFT4.SUSY.FlatLimit
