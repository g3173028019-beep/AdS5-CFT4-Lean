import AdS5CFT4.Protected.GiantTwoFormHopfNorm
/-! Local canonical normalization for the genuine mixed brane
vertex. Unit common Einstein radius and original flux convention
μ₃ L⁴ vol(S³)=N are physical inputs. The previously measured mixed
bulk coefficient κ multiplies |dA_G|² with A_G=(C−iyB)/√y. Real
canonical fields use −|dA_can|²/2. No normalized global AdS wave
function or quantum brane amplitude follows from this local result. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open Real
open Complex (I normSq normSq_ofReal normSq_apply)
open scoped ComplexConjugate

def κN(n:ℝ):ℝ:=n^2/(24*π^2)
theorem unit_bulk_coefficient{G10 G5 n:ℝ}(h10:0<G10)(h5:0<G5)(hn:0<n)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches 1 G10 G5)
 (fluxNewton:G5=π/(2*n^2)):
 hopfKinetic 1 G10=κN n:=by
 rw [actual_bulk_norm (by norm_num) h10 h5 eh,fluxNewton,κN]
 field_simp [hn.ne',pi_ne_zero]
 ring

def complexSource(y B C:ℝ):ℂ:=((C:ℂ)-I*y*B)/sqrt y

theorem actual_real_source_metric{y:ℝ}(hy:0<y)(B C:ℝ):
 normSq (complexSource y B C)=C^2/y+y*B^2:=by
 unfold complexSource
 rw [map_div₀,normSq_ofReal,mul_self_sqrt hy.le]
 simp [normSq_apply]
 field_simp [hy.ne']

theorem real_canonical_metric{y κ:ℝ}(hy:0<y)(hk:0<κ)(B C:ℝ):
 κ*normSq (complexSource y B C)=
 ((sqrt (2*κ*y)*B)^2+(sqrt (2*κ/y)*C)^2)/2:=by
 rw [actual_real_source_metric hy]
 simp only [mul_pow,sq_sqrt (show 0≤2*κ*y by positivity),sq_sqrt (show 0≤2*κ/y by positivity)]
 ring

def mixedDensity(n y f v b β c γ:ℝ):ℝ:=
 n*(quadratic y f v b β c γ-quadratic y f v 0 0 0 0-quadratic y 0 0 b β c γ)
theorem actual_mixed_density(n y f v b β c γ:ℝ):
 mixedDensity n y f v b β c γ=n*y*(v*b-4*f*β)-2*n*(c*f+γ*v):=by
 unfold mixedDensity quadratic;ring

def canonicalG(n κ:ℝ):ℝ:=sqrt n/sqrt (2*κ)
lemma NS_scale{n κ y:ℝ}(hn:0<n)(hk:0<κ)(hy:0<y):
 n*y/(sqrt (n*y)*sqrt (2*κ*y))=canonicalG n κ:=by
 rw [sqrt_mul hn.le,sqrt_mul (show 0≤2*κ by positivity),canonicalG]
 have A:=sq_sqrt hn.le
 have B:=sq_sqrt hy.le
 field_simp [(sqrt_pos.mpr hn).ne',(sqrt_pos.mpr hy).ne',(sqrt_pos.mpr (show 0<2*κ by positivity)).ne']
 nlinarith [A,B]

lemma RR_scale{n κ y:ℝ}(hn:0<n)(hk:0<κ)(hy:0<y):
 n/(sqrt (n*y)*sqrt (2*κ/y))=canonicalG n κ:=by
 rw [sqrt_mul hn.le,sqrt_div (show 0≤2*κ by positivity),canonicalG]
 have A:=sq_sqrt hn.le
 field_simp [(sqrt_pos.mpr hn).ne',(sqrt_pos.mpr hy).ne',(sqrt_pos.mpr (show 0<2*κ by positivity)).ne']
 nlinarith [A]

theorem actual_local_canonical_vertex{n κ y:ℝ}(hn:0<n)(hk:0<κ)(hy:0<y)
 (Q V B BM C CM:ℝ):
 mixedDensity n y (Q/sqrt (n*y)) (V/sqrt (n*y))
  (B/sqrt (2*κ*y)) (BM/sqrt (2*κ*y)) (C/sqrt (2*κ/y)) (CM/sqrt (2*κ/y))=
 canonicalG n κ*(V*B-4*Q*BM)-2*canonicalG n κ*(C*Q+CM*V):=by
 rw [actual_mixed_density]
 calc
  _=n*y/(sqrt (n*y)*sqrt (2*κ*y))*(V*B-4*Q*BM)-
    2*(n/(sqrt (n*y)*sqrt (2*κ/y)))*(C*Q+CM*V):=by
   field_simp [(sqrt_pos.mpr (show 0<n*y by positivity)).ne',
    (sqrt_pos.mpr (show 0<2*κ*y by positivity)).ne',
    (sqrt_pos.mpr (show 0<2*κ/y by positivity)).ne']
  _=_:=by rw [NS_scale hn hk hy,RR_scale hn hk hy]

theorem flux_coupling{n:ℝ}(hn:0<n):canonicalG n (κN n)=2*sqrt 3*π/sqrt n:=by
 have hp:0<κN n:=by unfold κN;positivity
 have G:0<canonicalG n (κN n):=by unfold canonicalG;positivity
 have T:0<2*sqrt 3*π/sqrt n:=by positivity
 have S:canonicalG n (κN n)^2=(2*sqrt 3*π/sqrt n)^2:=by
   unfold canonicalG
   rw [div_pow,sq_sqrt hn.le,sq_sqrt (show 0≤2*κN n by positivity),div_pow]
   simp only [mul_pow,sq_sqrt (by norm_num : 0≤(3:ℝ)),sq_sqrt hn.le,κN]
   field_simp [hn.ne',pi_ne_zero]
   ring
 rcases (sq_eq_sq_iff_eq_or_eq_neg.mp S) with H|H
 · exact H
 · linarith

#print axioms actual_real_source_metric
#print axioms actual_local_canonical_vertex
#print axioms flux_coupling
end AdS5CFT4.Protected.GiantTwoForm
