import AdS5CFT4.Protected.UniversalShortCubicGram
import AdS5CFT4.Protected.Mixed22ppFreeCoefficients
import AdS5CFT4.Protected.NonextremalOneBridgeDictionary

/-! Exact finite-N normalization of the universal charge-two cubic
on any same-charge half-BPS Hilbert sector. The short two-point
color norm is measured independently as 2(N²−1); the long Gram
is the original actual Gaussian measure. The fixed-charge SU(N)
large-N limit agrees with the independent Witten/S⁵ LMRS tree
vertex for the [0,p,0] single-particle scalar. Orthogonal long
states need not be restricted to single traces or to a Young ansatz.
The interacting protection theorem remains a physical premise. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Real Filter
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Protected.ChiralKK AdS5CFT4.Protected.RoundFive AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Nonextremal334 (t334 u334 v334 actual_polar_nulls actual_polar_pairs)
open scoped Classical Topology ComplexConjugate
variable {N:ℕ}

def shortNorm(N:ℕ):ℝ:=sqrt (Gaussian.inner (tTrace N 2) (tTrace N 2)).re
def unitShortMatrix(F G:P N):ℂ:=shortCubic F G/(shortNorm N:ℂ)
def unitShortDiag(F:P N):ℝ:=(shortCubic F F).re/(shortNorm N*(Gaussian.inner F F).re)
def finiteShortCurve(N p:ℕ):ℝ:=sqrt 2*p/sqrt ((N:ℝ)^2-1)

lemma measured_shortNorm(hN:2≤N):shortNorm N=sqrt 2*sqrt ((N:ℝ)^2-1):=by
 unfold shortNorm
 rw [centered_norm2 (by omega : 0<N)]
 rw [show 2*((N:ℂ)^2-1)=((2*((N:ℝ)^2-1):ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re,sqrt_mul (by norm_num : (0:ℝ)≤2)]

lemma positiveShortNorm(hN:2≤N):0<shortNorm N:=by
 have hn:(2:ℝ)≤N:=by exact_mod_cast hN
 rw [measured_shortNorm hN]
 exact mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (by nlinarith))

lemma ratio_short(hN:2≤N)(p:ℕ):2*(p:ℝ)/shortNorm N=finiteShortCurve N p:=by
 have hn:(2:ℝ)≤N:=by exact_mod_cast hN
 rw [measured_shortNorm hN,finiteShortCurve]
 have E:0<sqrt ((N:ℝ)^2-1):=sqrt_pos.2 (by nlinarith)
 have A:0<sqrt (2:ℝ):=sqrt_pos.2 (by norm_num)
 field_simp [A.ne',E.ne']
 linear_combination -(p:ℝ)*(sq_sqrt (by norm_num : (0:ℝ)≤2))

lemma triangle_edge_counts{p a b c:ℕ}(h1:a+b=2)(h2:a+c=p)(h3:b+c=p):
 a=1∧b=1∧c=p-1:=by omega

theorem normalized_short_matrix(hN:2≤N){p:ℕ}(F G:P N)
 (hf:centerDeriv F=0)(hg:centerDeriv G=0)(h:F.IsHomogeneous p):
 unitShortMatrix F G=(finiteShortCurve N p:ℂ)*Gaussian.inner F G:=by
 rw [unitShortMatrix,short_cubic_fullGram F G hf hg h]
 have E:((2*(p:ℝ)/shortNorm N:ℝ):ℂ)=(finiteShortCurve N p:ℂ):=congrArg Complex.ofReal (ratio_short hN p)
 push_cast at E
 rw [←E]
 ring

theorem orthogonal_short_zero(hN:2≤N){p:ℕ}(F G:P N)
 (hf:centerDeriv F=0)(hg:centerDeriv G=0)(h:F.IsHomogeneous p)(orth:Gaussian.inner F G=0):
 unitShortMatrix F G=0:=by rw [normalized_short_matrix hN F G hf hg h,orth,mul_zero]

theorem orthonormal_short_matrix{ι:Type*}[DecidableEq ι](hN:2≤N){p:ℕ}(state:ι→P N)
 (hd:∀i,centerDeriv (state i)=0)(hh:∀i,(state i).IsHomogeneous p)
 (hm:∀i j,Gaussian.inner (state i) (state j)=if i=j then 1 else 0)(i j:ι):
 unitShortMatrix (state i) (state j)=if i=j then (finiteShortCurve N p:ℂ) else 0:=by
 rw [normalized_short_matrix hN _ _ (hd i) (hd j) (hh i),hm]
 split <;>simp

theorem actual_unit_short_diagonal(hN:2≤N){p:ℕ}(F:P N)(nz:F≠0)(hf:centerDeriv F=0)(hp:F.IsHomogeneous p):
 unitShortDiag F=finiteShortCurve N p:=by
 rw [unitShortDiag,short_cubic_fullGram F F hf hf hp]
 have E:2*(p:ℂ)=((2*(p:ℝ):ℝ):ℂ):=by push_cast;rfl
 rw [E,Complex.re_ofReal_mul,←ratio_short hN]
 have A:0<(Gaussian.inner F F).re:=Gaussian.self_pos _ nz
 field_simp [A.ne',(positiveShortNorm hN).ne']

theorem short_curve_planar(p:ℕ):
 Tendsto (fun N:ℕ=>(N:ℝ)*finiteShortCurve N p) atTop (𝓝 (sqrt 2*p)):=by
 have I:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 have Z:Tendsto (fun N:ℕ=>1-((N:ℝ)⁻¹)^2) atTop (𝓝 1):=by simpa using tendsto_const_nhds.sub (I.pow 2)
 have S:Tendsto (fun N:ℕ=>sqrt (1-((N:ℝ)⁻¹)^2)) atTop (𝓝 1):=by
  simpa [Function.comp_def] using (continuous_sqrt.tendsto (1:ℝ)).comp Z
 have C:Tendsto (fun _ : ℕ=>sqrt 2*(p:ℝ)) atTop (𝓝 (sqrt 2*p)):=tendsto_const_nhds
 have E:=C.div S (by norm_num: (1:ℝ)≠0)
 simp only [div_one] at E
 apply E.congr'
 filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
 have hn:(2:ℝ)≤N:=by exact_mod_cast hN
 have hpos:0<(N:ℝ):=by linarith
 have D:1-((N:ℝ)⁻¹)^2=((N:ℝ)^2-1)/(N:ℝ)^2:=by field_simp [hpos.ne']
 change sqrt 2*(p:ℝ)/sqrt (1-((N:ℝ)⁻¹)^2)=(N:ℝ)*finiteShortCurve N p
 rw [D,sqrt_div' _ (sq_nonneg _),sqrt_sq hpos.le,finiteShortCurve,div_div_eq_mul_div]
 ring

def shortCharges(p:ℕ)(h:2≤p):Charges:=⟨1,p-1,1,by decide,by omega,by decide⟩

theorem true_bulk_short_same_weight{p:ℕ}(hN:0<N)(hp:2≤p)
 {x y w:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 unitWitten N (shortCharges p hp) t334 u334 v334 x y w=
 ((sqrt 2*p/N*angularShape (shortCharges p hp).data x y w:ℝ):ℂ):=by
 obtain ⟨ht,hu,hv⟩:=actual_polar_nulls
 obtain ⟨H1,H2,H3⟩:=actual_polar_pairs
 rw [normalized_all hN _ _ _ _ ht hu hv hxy hyw hxw]
 unfold tensorInvariant
 rw [H1,H2,H3]
 simp only [one_pow,mul_one]
 have A:sites (shortCharges p hp)=2*(p:ℝ)^2:=by
  unfold sites shortCharges Charges.k₁ Charges.k₂ Charges.k₃
  rw [show 1+(p-1)=p by omega,show p-1+1=p by omega]
  norm_num;ring
 rw [A,sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_sq (by positivity)]

#print axioms normalized_short_matrix
#print axioms actual_unit_short_diagonal
#print axioms short_curve_planar
#print axioms true_bulk_short_same_weight
end AdS5CFT4.Protected.OneBridge
