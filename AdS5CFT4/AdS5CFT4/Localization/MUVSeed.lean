import AdS5CFT4.Localization.MUVRaising
/-! # Weight zero is the original DGW theta lift, including the origin
The true raising identity starts from the already independently
defined signed lattice sum, not from a fitted weight-zero seed.
The localization identification and maximally U(1)_Y violating
Ward derivative relation remain named physical inputs.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial

theorem cost_origin(z:ℍ):cost z 0=0:=by unfold cost eisSummand;norm_num
theorem radial_zero_weight(n:ℕ)(z:ℍ)(v:Lattice):
    radial n 0 z v=(rankCell n (cost z v):ℂ)+if v=0 then ((∫t in Ioi (0:ℝ),B n t:ℝ):ℂ) else 0:=by
  by_cases V:v=0
  · subst v;rw [origin_exact,cost_origin];simp [rankCell]
  · unfold radial integrand rankCell latticeCell
    simp only [V,if_false,add_zero,pow_zero,one_mul, (cost_ne z v V).ne']
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    ring

theorem seed {n:ℕ}(N:2≤n)(z:ℍ):weighted n 0 z=(rankTheta n z:ℂ):=by
  unfold weighted rankTheta
  simp_rw [radial_zero_weight]
  have A:Summable (fun v:Lattice↦rankCell n (cost z v)):=
    .of_norm (by simpa only [Real.norm_eq_abs] using DGWRankLattice.absolute N z)
  have C:Summable (fun v:Lattice↦(rankCell n (cost z v):ℂ)):=
    Complex.ofRealCLM.summable A
  have O:Summable (fun v:Lattice↦if v=0 then ((∫t in Ioi (0:ℝ),B n t:ℝ):ℂ) else (0:ℂ)):=by
    exact (hasSum_ite_eq (0:Lattice) ((∫t in Ioi (0:ℝ),B n t:ℝ):ℂ)).summable
  rw [Summable.tsum_add C O,tsum_ite_eq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_tsum]
  push_cast;ring

def raise(w:ℕ)(F:ℝ→ℝ→ℂ)(x y:ℝ):ℂ:=
    y*(deriv (F x) y+I*deriv (fun a↦F a y) x)+w*F x y
def iterated(n:ℕ):ℕ→ℝ→ℝ→ℂ
  | 0 => Wxy n 0
  | w+1 => raise w (iterated n w)
/-- The actual weight-w function is a representative of every repeated
covariant derivative on the open upper half plane; no claim of
holomorphicity or spacetime n-point reconstruction. -/
theorem all_raises {n:ℕ}(N:2≤n)(w:ℕ)(x y:ℝ)(Y:0 < y):iterated n w x y=Wxy n w x y:=by
  induction w generalizing x y with
  | zero => rfl
  | succ w IH =>
    have X:(fun a↦iterated n w a y)=(fun a↦Wxy n w a y):=funext (fun a↦IH a y Y)
    have U:(iterated n w x)=ᶠ[𝓝 y](Wxy n w x):=by
      filter_upwards [lt_mem_nhds Y] with t T
      exact IH x t T
    unfold iterated raise
    rw [X,U.deriv_eq,IH x y Y]
    exact actual_raising_sum N w x y Y
#print axioms seed
#print axioms all_raises
end AdS5CFT4.Localization.MUV
