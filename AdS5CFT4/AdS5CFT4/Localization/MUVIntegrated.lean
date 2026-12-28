import AdS5CFT4.Localization.MUVLattice
/-! # Actual all-rank weighted lattice integral, absolute convergence
The mode at the lattice origin is retained, not silently removed.
Each nonzero lattice vector has a positive cost and true L1 radial
Gaussian decay; the origin is integrable by B_N's independent bound.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial

theorem R_zero(m n x y:ℝ)(Y:0 < y): R m n x y=0↔m=0∧n=0:=by
  constructor
  · intro H
    unfold R at H
    have N:n*y=0:=by nlinarith [sq_nonneg (m+n*x)]
    have M:m+n*x=0:=by nlinarith [sq_nonneg (n*y)]
    rcases mul_eq_zero.mp N with N|N
    · subst n;simpa using M
    · exact (Y.ne' N).elim
  · rintro ⟨rfl,rfl⟩;simp [R]
theorem cost_ne(z:ℍ)(v:Lattice)(V:v≠0):0 < cost z v:=by
  have E:=cost_real z v 1
  rw [mul_one] at E
  rw [E];unfold Q
  apply mul_pos (by positivity)
  apply lt_of_le_of_ne (R_nonneg _ _ _ _)
  intro B
  obtain ⟨M,N⟩: (v 1:ℝ)=0∧(v 0:ℝ)=0:=(R_zero _ _ _ _ z.im_pos).1 B.symm
  apply V
  funext i;fin_cases i
  · exact_mod_cast N
  · exact_mod_cast M

theorem cell_origin(w:ℕ)(z:ℍ)(t:ℝ):
    latticeCell w z 0 t=if w=0 then 1 else 0:=by
  rw [cell_real]
  cases w with
  | zero => simp [cell,L,chi,plus,minus]
  | succ w => simp [cell,L,chi,plus,minus]

def integrand(n w:ℕ)(z:ℍ)(v:Lattice)(t:ℝ):ℂ:=(B n t:ℂ)*latticeCell w z v t
def radial(n w:ℕ)(z:ℍ)(v:Lattice):ℂ:=∫ t in Ioi (0:ℝ),integrand n w z v t

theorem int_nonzero {n:ℕ}(N:2≤n)(w:ℕ)(z:ℍ)(v:Lattice)(V:v≠0):
    IntegrableOn (integrand n w z v) (Ioi (0:ℝ)):=by
  have P:=cost_ne z v V
  apply ((gamma_i (show 0<cost z v/2 by positivity)).const_mul (coefficientMass n*weightBound w)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold integrand B latticeCell;fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤coefficientMass n*t*(weightBound w*Real.exp (-cost z v*t/2)):=
      mul_le_mul (B_linear N T.out.le) (cell_norm_bound w z v T.out.le) (norm_nonneg _) (mul_nonneg (mass_nonneg n) T.out.le)
    _=_:=by ring_nf
theorem origin_int {n:ℕ}(N:2≤n)(w:ℕ)(z:ℍ):IntegrableOn (integrand n w z 0) (Ioi (0:ℝ)):=by
  unfold integrand;simp_rw [cell_origin]
  exact (B_integrable N).ofReal.mul_const _
theorem integrable {n:ℕ}(N:2≤n)(w:ℕ)(z:ℍ)(v:Lattice):IntegrableOn (integrand n w z v) (Ioi (0:ℝ)):=by
  by_cases V:v=0
  · subst v;exact origin_int N w z
  · exact int_nonzero N w z v V

theorem radial_bound {n:ℕ}(N:2≤n)(w:ℕ)(z:ℍ)(v:Lattice)(V:v≠0):
    ‖radial n w z v‖≤4*coefficientMass n*weightBound w/(cost z v)^2:=by
  have P:=cost_ne z v V
  unfold radial
  apply (norm_integral_le_integral_norm _).trans
  calc
    _≤∫t in Ioi (0:ℝ),(coefficientMass n*weightBound w)*(t*Real.exp (-(cost z v/2)*t)):=by
      apply integral_mono_ae (integrable N w z v).norm ((gamma_i (show 0<cost z v/2 by positivity)).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _≤(coefficientMass n*t)*(weightBound w*Real.exp (-cost z v*t/2)):=
          mul_le_mul (B_linear N T.out.le) (cell_norm_bound w z v T.out.le) (norm_nonneg _) (mul_nonneg (mass_nonneg n) T.out.le)
        _=_:=by ring_nf
    _=_:=by rw [integral_const_mul,igamma (show 0<cost z v/2 by positivity)];ring

theorem origin_exact(n w:ℕ)(z:ℍ):
    radial n w z 0=(if w=0 then 1 else 0)*(∫t in Ioi (0:ℝ),B n t:ℝ):=by
  unfold radial integrand
  simp_rw [cell_origin]
  rw [integral_mul_const,integral_complex_ofReal]
  ring

theorem cost_summable(z:ℍ):Summable (fun v:Lattice↦1/(cost z v)^2):=by
  have M:=(summable_norm_eisSummand (k:=4) (by decide) z).mul_left (z.im^2/π^2)
  apply M.congr
  intro v
  unfold cost eisSummand
  simp only [norm_zpow];norm_num
  field_simp [z.im_pos.ne',pi_ne_zero] <;> ring

theorem absolute {n:ℕ}(N:2≤n)(w:ℕ)(z:ℍ):Summable (fun v:Lattice↦‖radial n w z v‖):=by
  have M:Summable (fun v:Lattice↦4*coefficientMass n*weightBound w*(1/(cost z v)^2)):=
    (cost_summable z).mul_left _
  let f:=fun v:Lattice↦if v=0 then ‖radial n w z v‖ else 4*coefficientMass n*weightBound w*(1/(cost z v)^2)
  have F:Summable f:=by
    convert M.update 0 ‖radial n w z 0‖ using 1
    funext v;by_cases V:v=0<;>simp [f,Function.update,V]
  apply F.of_nonneg_of_le (fun _↦norm_nonneg _)
  intro v;by_cases V:v=0
  · simp [f,V]
  · rw [show f v=4*coefficientMass n*weightBound w*(1/(cost z v)^2) by simp [f,V]]
    convert radial_bound N w z v V using 1 <;>ring

def weighted(n w:ℕ)(z:ℍ):ℂ:=1/2*∑' v,radial n w z v
theorem radial_cov(n w:ℕ)(g:SL(2,ℤ))(z:ℍ)(v:Lattice):
    radial n w (g•z) v=angular g z^w*radial n w z (reindex g v):=by
  unfold radial integrand
  simp_rw [cell_cov]
  calc
    _=∫t in Ioi (0:ℝ),angular g z^w*((B n t:ℂ)*latticeCell w z (reindex g v) t):=by apply integral_congr_ae;filter_upwards with t;ring
    _=_:=by rw [integral_const_mul]
theorem modular(n w:ℕ)(g:SL(2,ℤ))(z:ℍ):
    weighted n w (g•z)=angular g z^w*weighted n w z:=by
  unfold weighted
  simp_rw [radial_cov]
  rw [tsum_mul_left,(reindex g).tsum_eq (radial n w z)]
  ring
#print axioms absolute
#print axioms modular
end AdS5CFT4.Localization.MUV
