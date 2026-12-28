import AdS5CFT4.Localization.WallGeneralSource
import AdS5CFT4.Localization.WallNormalJet
/-! Actual all-order derivatives of the arbitrary-direction
normal-ordered Weyl source. Cauchy bounds of the *entire* source,
rather than guessed Hermite moments, give a genuine Gaussian L¹
dominant even when complex t is used to estimate the real slice. -/
noncomputable section
open Real Complex Finset MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace AdS5CFT4.Localization.WallGeneralSource
open WallCartan WallHyper WallRootLimit WallGaussianPair

def aCoeff{n:ℕ}(s:ℂ)(v:C n):ℂ:=(π:ℂ)/(2*s)*((‖v‖^2:ℝ):ℂ)
def bCoeff{n:ℕ}(v x:C n)(w:Equiv.Perm (Fin n)):ℂ:=iq*((inner ℝ (weyl w v) x):ℂ)

def angleJet{n:ℕ}(s:ℂ)(k:ℕ)(t:ℂ)(v x:C n):ℂ:=
  W s x*∑w:Equiv.Perm (Fin n),eps w*modeJet (aCoeff s v) (bCoeff v x w) k t

theorem angleJet_zero{n:ℕ}(s t:ℂ)(v x:C n):angleJet s 0 t v x=packet s t v x:=by
  unfold angleJet packet
  have E:(∑w:Equiv.Perm (Fin n),eps w*modeJet (aCoeff s v) (bCoeff v x w) 0 t)=
      halfSpur s t v*raw t v x:=by
    unfold halfSpur raw aCoeff bCoeff
    rw [mul_sum]
    apply sum_congr rfl;intro w _
    rw [modeJet_zero,Complex.exp_add]
    rw [show iq*((inner ℝ (weyl w v) x):ℂ)*t=iq*t*((inner ℝ (weyl w v) x):ℂ) by ring,
        show (π:ℂ)/(2*s)*((‖v‖^2:ℝ):ℂ)*t^2=(π:ℂ)/(2*s)*t^2*((‖v‖^2:ℝ):ℂ) by ring]
    ring
  rw [E]
  ring

theorem angleJet_deriv{n:ℕ}(s:ℂ)(k:ℕ)(t:ℂ)(v x:C n):
    HasDerivAt (fun z:ℂ↦angleJet s k z v x) (angleJet s (k+1) t v x) t:=by
  unfold angleJet
  exact (HasDerivAt.fun_sum (u:=univ) (fun w _↦
    (modeJet_deriv (aCoeff s v) (bCoeff v x w) k t).const_mul (eps w))).const_mul (W s x)

theorem angleJet_iterated{n:ℕ}(s:ℂ)(k:ℕ)(v x:C n):
    iteratedDeriv k (fun t:ℂ↦packet s t v x)=fun t:ℂ↦angleJet s k t v x:=by
  induction k with
  | zero=>funext t;simpa [iteratedDeriv_zero] using (angleJet_zero s t v x).symm
  | succ k ih=>rw [iteratedDeriv_succ,ih];funext t;exact (angleJet_deriv s k t v x).deriv

theorem angleJet_cont{n:ℕ}(s:ℂ)(k:ℕ)(t:ℂ)(v:C n):
    Continuous (fun x:C n↦angleJet s k t v x):=by
  unfold angleJet
  apply Continuous.mul (by unfold W;fun_prop)
  apply continuous_finsetSum;intro w _
  apply Continuous.const_mul
  apply (modeJet_contB (aCoeff s v) k t).comp
  unfold bCoeff
  fun_prop

theorem bCoeff_bound{n:ℕ}(v x:C n)(w:Equiv.Perm (Fin n)):
    ‖bCoeff v x w‖≤q*‖v‖*‖x‖:=by
  unfold bCoeff iq
  rw [norm_mul,norm_mul,Complex.norm_real,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold q;positivity)]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (weyl w v) x)
    (by unfold q;positivity)).trans_eq (by rw [(weyl w).norm_map];ring)

theorem eps_norm{n:ℕ}(w:Equiv.Perm (Fin n)):‖eps w‖=1:=by
  rcases Int.units_eq_one_or w.sign with H|H <;> simp [eps,H]

theorem W_norm{n:ℕ}(s:ℂ)(x:C n):‖W s x‖=Real.exp (-(π*s.re)*‖x‖^2):=by
  unfold W
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def jetEnv{n:ℕ}(s:ℂ)(k:ℕ)(v x:C n):ℝ:=
  (n.factorial:ℝ)*(k.factorial:ℝ)*Real.exp (4*‖aCoeff s v‖+(2*q*‖v‖)^2/(2*π*s.re))*
    Real.exp (-(π*s.re/2)*‖x‖^2)

theorem angleJet_bound{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ){t:ℂ}(T:‖t‖≤1)(v x:C n):
    ‖angleJet s k t v x‖≤jetEnv s k v x:=by
  have A:0<π*s.re:=mul_pos pi_pos S0
  have H:‖∑w:Equiv.Perm (Fin n),eps w*modeJet (aCoeff s v) (bCoeff v x w) k t‖≤
        (n.factorial:ℝ)*((k.factorial:ℝ)*Real.exp (4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖))):=by
    calc _≤∑w:Equiv.Perm (Fin n),‖eps w*modeJet (aCoeff s v) (bCoeff v x w) k t‖:=norm_sum_le _ _
         _≤∑_w:Equiv.Perm (Fin n),(k.factorial:ℝ)*Real.exp (4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)):=by
          apply sum_le_sum;intro w _
          rw [norm_mul,eps_norm,one_mul]
          apply (modeJet_bound _ _ k T).trans
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          linarith [bCoeff_bound v x w]
         _=_:=by simp [Fintype.card_perm]
  have E:-(π*s.re)*‖x‖^2+4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)≤
      4*‖aCoeff s v‖+(2*q*‖v‖)^2/(2*π*s.re) - (π*s.re/2)*‖x‖^2:=by
    apply (le_of_mul_le_mul_left (a:=2*π*s.re) _ (by positivity))
    field_simp [pi_ne_zero,S0.ne']
    nlinarith only [sq_nonneg ((π*s.re)*‖x‖-2*q*‖v‖)]
  unfold angleJet
  rw [norm_mul,W_norm]
  calc _≤Real.exp (-(π*s.re)*‖x‖^2)*((n.factorial:ℝ)*((k.factorial:ℝ)*Real.exp (4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)))):=
        mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
       _=(n.factorial:ℝ)*(k.factorial:ℝ)*Real.exp (-(π*s.re)*‖x‖^2+4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)):=by
          have R:Real.exp (-(π*s.re)*‖x‖^2+4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖))=
              Real.exp (-(π*s.re)*‖x‖^2)*Real.exp (4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)):=by
            rw [show -(π*s.re)*‖x‖^2+4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)=
              -(π*s.re)*‖x‖^2+(4*‖aCoeff s v‖+2*(q*‖v‖*‖x‖)) by ring,Real.exp_add]
          rw [R]
          ring
       _≤(n.factorial:ℝ)*(k.factorial:ℝ)*Real.exp (4*‖aCoeff s v‖+(2*q*‖v‖)^2/(2*π*s.re) - (π*s.re/2)*‖x‖^2):=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr E) (by positivity)
       _=_:=by unfold jetEnv;rw [sub_eq_add_neg,Real.exp_add,neg_mul];ring

theorem jetEnv_integrable{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ)(v:C n):Integrable (jetEnv s k v):=by
  have A:0<π*s.re/2:=by positivity
  have H:Integrable (fun x:C n↦Real.exp (-(π*s.re/2)*‖x‖^2)):=by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm A]
    positivity
  unfold jetEnv
  exact H.const_mul _
#print axioms angleJet_deriv
#print axioms angleJet_bound
end AdS5CFT4.Localization.WallGeneralSource
