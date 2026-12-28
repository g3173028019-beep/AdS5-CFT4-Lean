import AdS5CFT4.Localization.WallCoulombMassShift
import AdS5CFT4.Localization.WallCoulombMassFourier
/-! Actual real opposite masses in the Coulomb gluing measure
are evaluated independently by shifted beta Fourier gluing.
For m=η/2 this is compared to the previously proven *massless*
Higgs hypermultiplet contractions in nonzero dimensionless FI η.
The physical mass/FI mirror map and sign of the root are inputs;
the full all-p correlator equality is not assumed. -/
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.WallCoulomb
open WallHiggs (h twoPoint)
open BoundaryMatter
open AdS5CFT4.SUSY.BetaContour

theorem pair_shift(p:ℕ)(m x:ℝ):
    Complex.Gamma (plus (a p) m+AdS5CFT4.SUSY.BetaContour.freq x)*
      Complex.Gamma (minus b m-AdS5CFT4.SUSY.BetaContour.freq x)=pairGamma p (-2*π*x+m):=by
  unfold pairGamma a b plus minus AdS5CFT4.SUSY.BetaContour.freq
  push_cast
  congr 1 <;> congr 1 <;>ring

theorem beta_shift_product(p:ℕ)(m t:ℝ):
    L (plus (a p) (-m)) (minus b (-m)) t*L (minus b m) (plus (a p) m) t=
      L (conj (BoundaryMatter.freq (2+2*p) (2*m))) (BoundaryMatter.freq (2+2*p) (2*m)) t:=by
  unfold L plus minus a b BoundaryMatter.freq
  rw [←Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem mass_beta(p:ℕ)(m:ℝ):
    (∫t,L (plus (a p) (-m)) (minus b (-m)) t*L (minus b m) (plus (a p) m) t)=
      2*(π:ℂ)*(gammaWeight (2+2*p) (2*m):ℂ):=by
  simp_rw [beta_shift_product]
  have P:0<(BoundaryMatter.freq (2+2*p) (2*m)).re:=by unfold BoundaryMatter.freq;simp [Complex.mul_re,Complex.div_re];positivity
  have Q:0<(conj (BoundaryMatter.freq (2+2*p) (2*m))).re:=by simpa using P
  rw [euler Q P,ratio,Complex.Gamma_conj,mul_comm (conj (Complex.Gamma _)),
    Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have H:conj (BoundaryMatter.freq (2+2*p) (2*m))+BoundaryMatter.freq (2+2*p) (2*m)=
      (((2+2*p:ℕ):ℝ):ℂ):=by
    unfold BoundaryMatter.freq
    push_cast
    simp [Complex.conj_ofNat]
    ring
  rw [H,Complex.Gamma_ofReal]
  unfold gammaWeight
  push_cast
  have G:Real.Gamma (↑(2+2*p:ℕ))≠0:=(Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [pi_ne_zero,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero,
    show ((Real.Gamma (↑(2+2*p:ℕ))):ℂ)≠0 by exact_mod_cast G]
  <;>ring

theorem actual_mass_integral(p:ℕ)(m:ℝ):
    (∫σ,massKernel m p σ)=((p.factorial:ℝ)^2*gammaWeight (2+2*p) (2*m):ℝ):=by
  have A:0<a p:=by unfold a;positivity
  have B:0<b:=by norm_num [b]
  have H:=shifted_glue A B m
  simp_rw [pair_shift] at H
  rw [show (fun x:ℝ=>pairGamma p (-2*π*x+m)*pairGamma p (-2*π*x+ -m))=
      (fun x=>pairGamma p (x+m)*pairGamma p (x-m)) ∘ fun x=>-2*π*x by funext x;dsimp [Function.comp_def];rw [sub_eq_add_neg]] at H
  change (∫x:ℝ,(fun σ=>pairGamma p (σ+m)*pairGamma p (σ-m)) (-2*π*x))=_ at H
  rw [Measure.integral_comp_mul_left (fun σ=>pairGamma p (σ+m)*pairGamma p (σ-m)) (-2*π),abs_inv,abs_of_neg (show -(2:ℝ)*π<0 by linarith [pi_pos]),neg_mul,neg_neg,
    Complex.real_smul,mass_beta,show a p+b=(p:ℝ)+1 by unfold a b;ring,Real.Gamma_nat_eq_factorial] at H
  simp_rw [true_mass_kernel]
  rw [integral_div]
  push_cast at H ⊢
  have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  field_simp [P] at H ⊢
  linear_combination H

theorem mass_kernel_L1(p:ℕ)(m:ℝ):Integrable (massKernel m p):=by
  apply Integrable.of_integral_ne_zero
  rw [actual_mass_integral]
  exact Complex.ofReal_ne_zero.mpr (show 0<(p.factorial:ℝ)^2*gammaWeight (2+2*p) (2*m)
    from mul_pos (by positivity [Nat.factorial_pos p]) (gammaWeight_pos (by omega) _)).ne'

theorem weight_mass_actual(m:ℝ):
    (∫σ,massWeight m σ)=(gammaWeight 2 (2*m):ℂ):=by
  simpa [massKernel,massWeight,rise] using actual_mass_integral 0 m

def neutralMassMoment(m ℓ:ℝ)(p:ℕ):ℂ:=
    (∫σ,massDensity m ℓ p σ)/(∫σ,massWeight m σ)

theorem mass_moment_L1(m ℓ:ℝ)(p:ℕ):Integrable (massDensity m ℓ p):=by
  simp_rw [show massDensity m ℓ p=fun σ=>massKernel m p σ/(ℓ:ℂ)^(2*p) from funext (charge_mass_density m ℓ p)]
  exact (mass_kernel_L1 p m).div_const _

theorem exact_mass_moment(m ℓ:ℝ)(p:ℕ):
    neutralMassMoment m ℓ p=
      (p.factorial:ℂ)^2*(WallHiggs.ratio 2 (2*m) p:ℂ)/(ℓ:ℂ)^(2*p):=by
  unfold neutralMassMoment
  simp_rw [charge_mass_density]
  rw [integral_div,actual_mass_integral,weight_mass_actual,WallHiggs.measured_ratio (by decide)]
  push_cast
  have P:(gammaWeight 2 (2*m):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (gammaWeight_pos (by decide) _).ne'
  rw [div_div,div_eq_mul_inv,mul_inv_rev]
  calc _=(p.factorial:ℂ)^2*(WallHiggs.ratio 2 (2*m) p:ℂ)*
      ((gammaWeight 2 (2*m):ℂ)*(gammaWeight 2 (2*m):ℂ)⁻¹)*((ℓ:ℂ)^(2*p))⁻¹:=by ring
       _=_:=by rw [mul_inv_cancel₀ P,mul_one,div_eq_mul_inv]

theorem massive_mirror{ℓ:ℝ}(E:0<ℓ){δ:ℝ}(D:δ≠0)(η:ℝ)(p:ℕ):
    twoPoint 2 η ℓ δ p=(-1:ℂ)^p*neutralMassMoment (η/2) ℓ p:=by
  rw [WallHiggs.measured_twoPoint E (by decide) η D p,exact_mass_moment,
    show 2*(η/2)=η by ring,WallHiggs.amplitude]
  push_cast
  ring

#print axioms actual_mass_integral
#print axioms mass_moment_L1
#print axioms massive_mirror
end AdS5CFT4.Localization.WallCoulomb
