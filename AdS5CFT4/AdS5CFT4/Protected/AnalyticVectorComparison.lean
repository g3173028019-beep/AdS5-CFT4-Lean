import AdS5CFT4.Protected.AnalyticSuperPropagator
import AdS5CFT4.Protected.AnalyticVectorPrimary
import AdS5CFT4.Protected.AnalyticVectorChart
import AdS5CFT4.Protected.NumberPrimaryDictionary
import AdS5CFT4.Protected.MixedKKVectorThree
/-! Independent field-theory readout of the selected mixed short
vector coefficient. The finite-rank Gaussian 20′ scalar insertion
is the independent starting norm. The odd-cell three-point ansatz
and the identification of its derivative-subtracted component as
the protected primary are the specified analytic superspace inputs.
Its coefficient and norm are computed, including actual Lorentz/R
polarization factors, and compared to the independently checked
IIB cubic + Witten integral. No full interacting nonrenormalization
or finite-N bulk loop correction is being assumed as a theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Real RoundFive MixedExchange MixedExchange.VectorVertex
open scoped ComplexConjugate
lemma determinant_shift (x:Chart)(t:ℂ):(x+Matrix.single 0 0 t).det=x.det+t*x 1 1:=by
 simp [Matrix.det_fin_two,Matrix.add_apply,Matrix.single_apply];ring
lemma inv00(y:Chart):y⁻¹ 0 0=y 1 1/y.det:=by
 rw [Matrix.inv_def,Matrix.adjugate_fin_two]
 simp [Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
lemma true_rate(x y:Chart):rate x y=(x 1 1/x.det)*(y 1 1/y.det):=by
 rw [rate,inv00];ring
theorem body_shift(x y:Chart)(hx:x.det≠0)(hy:y.det≠0){t s:ℂ}
 (ht:1+(x 1 1/x.det)*t≠0):
 g0 (x+Matrix.single 0 0 t) (y+Matrix.single 0 0 s)/g0 x y=
 (1+(y 1 1/y.det)*s)/(1+(x 1 1/x.det)*t):=by
 unfold g0;rw [determinant_shift,determinant_shift]
 have e:x.det+t*x 1 1=x.det*(1+(x 1 1/x.det)*t):=by field_simp [hx] <;>ring
 rw [e];field_simp [hx,hy,ht] <;>ring
theorem rate_shift(x y:Chart)(hx:x.det≠0)(hy:y.det≠0){t s:ℂ}
 (ht:1+(x 1 1/x.det)*t≠0)(hs:1+(y 1 1/y.det)*s≠0):
 rate (x+Matrix.single 0 0 t) (y+Matrix.single 0 0 s)=
 (x 1 1/x.det)/(1+(x 1 1/x.det)*t)*((y 1 1/y.det)/(1+(y 1 1/y.det)*s)):=by
 rw [true_rate,determinant_shift,determinant_shift]
 simp [Matrix.add_apply,Matrix.single_apply]
 have e:x.det+t*x 1 1=x.det*(1+(x 1 1/x.det)*t):=by field_simp [hx] <;>ring
 have f:y.det+s*y 1 1=y.det*(1+(y 1 1/y.det)*s):=by field_simp [hy] <;>ring
 rw [e,f];field_simp [hx,hy,ht,hs] <;>ring
theorem actual_raw_shift {p:ℕ}(hp:0<p)(x y:Chart)(hx:x.det≠0)(hy:y.det≠0){t s:ℂ}
 (ht:1+(x 1 1/x.det)*t≠0)(hs:1+(y 1 1/y.det)*s≠0):
 (p:ℂ)*rate (x+Matrix.single 0 0 t) (y+Matrix.single 0 0 s)*
 ((g0 (x+Matrix.single 0 0 t) (y+Matrix.single 0 0 s)/g0 x y)^p)=
 raw2 p (x 1 1/x.det) (y 1 1/y.det) t s:=by
 rw [rate_shift x y hx hy ht hs,body_shift x y hx hy ht,div_pow]
 unfold raw2 Xpart Ypart
 let a:=x 1 1/x.det
 let b:=y 1 1/y.det
 let U:=1+a*t
 let V:=1+b*s
 have hU:U≠0:=ht
 have hV:V≠0:=hs
 change (p:ℂ)*(a/U*(b/V))*(V^p/U^p)=
    (p:ℂ)*a*b*U⁻¹^(p+1)*V^(p-1)
 have E:V^p=V^(p-1)*V:=by nth_rw 1 [show p=p-1+1 by omega];rw [pow_succ]
 rw [inv_pow,pow_succ,E]
 field_simp [hU,hV] <;>ring
/-- Actual analytical scalar 20′ unit component has overlap 1/2
with the general polarization tensor convention; no bulk correlator
is used to fix this numerical factor. -/
lemma scalar_overlap(n:ℕ):
 (∑ i:Fin 4,RoundFive.tensorInvariant (NumberPrimary.waveH i) NumberPrimary.waveZ NumberPrimary.waveBar
  (NumberPrimary.charge2 n).p (NumberPrimary.charge2 n).q (NumberPrimary.charge2 n).r)/
 (4*(2:ℂ)^(n+2))=1/2:=by
 simp_rw [NumberPrimary.invariant_for n]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,pow_succ (2:ℂ) (n+1)]
 field_simp <;>ring
def scalarSq(N p:ℕ):ℝ:=(2*NumberPrimary.normalized ((NumberPrimary.genericMat (N:=N))^p).trace)^2
theorem actual_scalarSq{N p:ℕ}(hN:0<N)(hp:((NumberPrimary.genericMat (N:=N))^p).trace≠0):
 scalarSq N p=2*(p:ℝ)^2/(N:ℝ)^2:=by
 rw [scalarSq,NumberPrimary.finite_U hp]
 have h:0<(N:ℝ):=by exact_mod_cast hN
 field_simp [h.ne',(Real.sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne']
 rw [Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
 ring
def Rpol(n:ℕ)(u v y z:Six):ℂ:=scalar u v*scalar y v^n*(scalar u z*scalar y v-scalar u y*scalar z v)
def RnormSq(n:ℕ)(u v y z:Six):ℝ:=
 (scalar u (bar6 u)).re^2*(scalar v (bar6 v)).re^(n+2)*
 ((scalar y (bar6 y)).re^n*
  ((scalar y (bar6 y)).re*(scalar z (bar6 z)).re-
   (scalar y (bar6 z)*scalar z (bar6 y)).re))
def selectedR(n:ℕ):ℝ:=(Rpol n balanced em ep ez).re^2/RnormSq n balanced em ep ez
/-- The harmonic derivative difference is exactly the hook tensor contraction,
not an assumed overlap between the bulk and CFT polarisations. -/
theorem hook_source(n:ℕ)(u v y z:Six)(uy:scalar u y≠0)(vy:scalar v y≠0):
 scalar u v*scalar u y*scalar v y^(n+1)*
 (scalar u z/scalar u y-scalar v z/scalar v y)=Rpol n u v y z:=by
 unfold Rpol
 rw [pow_succ,scalar_symm v y,scalar_symm v z]
 field_simp [uy,show scalar y v≠0 by rw [scalar_symm y v];exact vy] <;>ring
theorem selectedR_value(n:ℕ):selectedR n=1/4:=by
 obtain ⟨uu,un,vn,uv,uy,uz,ya,zb,yb,za⟩:=balancing
 rw [selectedR,Rpol,RnormSq,uv,uy,uz,tests.2.2.1,un,vn,ya,zb,yb,za]
 norm_num [pow_add,one_div,inv_pow]
 field_simp <;>ring_nf
 rw [←mul_pow];norm_num
def cftSq(N n:ℕ):ℝ:=scalarSq N (n+2)*(((n:ℝ)+1)/((n:ℝ)+2))^2/
 ((((n:ℝ)+2)^2-1)/2)*selectedR n
theorem actual_CFT_coefficient{N:ℕ}(hN:0<N)(n:ℕ)
 (hp:((NumberPrimary.genericMat (N:=N))^(n+2)).trace≠0):
 cftSq N n=((n:ℝ)+1)/(((n:ℝ)+3)*(N:ℝ)^2):=by
 unfold cftSq
 rw [actual_scalarSq hN hp,selectedR_value]
 push_cast
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 field_simp [H] <;>ring_nf
 have Hq:0<3+(n:ℝ)*4+(n:ℝ)^2:=by positivity
 field_simp [Hq.ne'] <;>ring
theorem independent_bridge{N:ℕ}(hN:0<N)(n:ℕ)
 (hp:((NumberPrimary.genericMat (N:=N))^(n+2)).trace≠0):
 cftSq N n=OPEsq N n:=by rw [actual_CFT_coefficient hN n hp,selected_coefficient N n hN]
def scalarSqSU(N p:ℕ):ℝ:=(2*NumberPrimary.normalized ((NumberPrimary.SUmat N)^p).trace)^2
def cftSqSU(N n:ℕ):ℝ:=scalarSqSU N (n+2)*(((n:ℝ)+1)/((n:ℝ)+2))^2/
 ((((n:ℝ)+2)^2-1)/2)*selectedR n
theorem finite_SU_read{N:ℕ}(hN:2≤N)(n:ℕ)(hp:((NumberPrimary.SUmat N)^(n+2)).trace≠0):
 cftSqSU N n=((n:ℝ)+1)/(((n:ℝ)+3)*((N:ℝ)^2-1)):=by
 unfold cftSqSU scalarSqSU
 rw [NumberPrimary.finite_SU (by omega:0<N) hp,selectedR_value]
 rw [Nat.cast_sub (Nat.one_le_pow 2 N (by omega:0<N))];push_cast
 have H:(0:ℝ)<(N:ℝ)^2-1:=by
   have HN:2≤(N:ℝ):=by exact_mod_cast hN
   nlinarith
 have Q:0<2*((N:ℝ)^2-1):=by positivity
 field_simp [(Real.sqrt_pos.mpr Q).ne',H.ne']
 rw [Real.sq_sqrt Q.le]
 ring_nf
 have Hq:0<3+(n:ℝ)*4+(n:ℝ)^2:=by positivity
 field_simp [Hq.ne'] <;>ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.independent_bridge
#print axioms AdS5CFT4.Protected.Analytic.finite_SU_read
