import AdS5CFT4.SUSY.ComplexBetaGlue
import AdS5CFT4.SUSY.LightconePlateau
import AdS5CFT4.SUSY.InverseMellinDomain
import AdS5CFT4.SUSY.PositionIntegratedMellin

/-! # The growing real interval is the full inner inverse, not a pole ansatz
A basis of contact derivative numerators is (2−p)_n(2−q)_j.
An exact Fourier inversion at unspecialized q yields the log-interval
average times two Gamma pairs. All product integrals have their real
absolute convergence checked on the original common contour. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Lightcone
open BetaContour StrongIntegrated Schwinger AdS4CFT3.MellinContactDoubleFourier

def basis (n j:ℕ):Amp:=fun p q _↦rise (2-p) n*rise (2-q) j
def outer (n j:ℕ)(y:ℝ):=pair (2+p₀) b₀ y*pair (2+p₀+n) (b₀+j) y
def energy (y:ℝ):ℂ:=2+P y

theorem cre (y:ℝ):(energy y).re=2+p₀:=by simp [energy,re_p]
theorem rise_yn (t:ℝ)(n:ℕ):‖G t‖^2*‖rise (2-P t) n‖=‖pair b₀ (b₀+n) t‖:=by
  have E:((b₀+n:ℝ):ℂ)-freq t=(2-P t)+n:=by rw [low];push_cast;ring
  unfold pair;rw [norm_mul,sym_gamma,E,recurrent (by rw [leg_re];norm_num),norm_mul]
  change _=‖G t‖*(‖G t‖*‖rise (2-P t) n‖);ring

theorem base_domain (n j:ℕ):domain (basis n j):=by
  have c:Continuous (input (basis n j)):=invGamma_cont.mul
    ((((rise_cont n).comp (continuous_const.sub P_cont)).comp continuous_snd).mul
      (((rise_cont j).comp (continuous_const.sub P_cont)).comp continuous_fst))
  refine ⟨c,?_⟩
  apply (six_int (a:=b₀) (b:=b₀+n) (c:=b₀) (d:=b₀+j) (e:=b₀) (f:=b₀) (by norm_num) (by positivity)
    (by norm_num) (by positivity) (by norm_num) (by norm_num)).norm.mono' c.aestronglyMeasurable
  filter_upwards with z
  unfold input basis coupled;simp only [norm_mul,norm_pow]
  change (‖G z.2‖*‖G z.1‖*‖G _‖)^2*(‖rise (2-P z.2) n‖*‖rise (2-P z.1) j‖)≤_
  rw [←rise_yn,←rise_yn,show ‖pair b₀ b₀ (-(z.2+z.1))‖=‖G (-(z.2+z.1))‖^2 by
    simpa [rise] using (rise_yn (-(z.2+z.1)) 0).symm]
  apply le_of_eq;ring

theorem inverse_int {M:Amp}(h:domain M){U V:ℝ}(u:0<U)(v:0<V):
    Integrable (fun s:ℝ×ℝ↦input M s*powc U (P s.2)*powc V (P s.1-2)) (volume.prod volume):=by
  apply ((h.2.norm.mul_const (U^p₀)).mul_const (V^(p₀-2))).mono'
    (Continuous.aestronglyMeasurable (h.1.mul ((Complex.continuous_exp.comp
    (continuous_const.mul (P_cont.comp continuous_snd)))) |>.mul (Complex.continuous_exp.comp
    (continuous_const.mul ((P_cont.comp continuous_fst).sub continuous_const)))))
  filter_upwards with s
  change ‖input M s*powc U (P s.2)*powc V (P s.1-2)‖≤‖input M s‖*U^p₀*V^(p₀-2)
  simp [norm_mul,pc_norm _ _ u,pc_norm _ _ v,re_p]

theorem phaseU (R x:ℝ):
    powc (exp (-R)) (P x)=(exp (-R*p₀):ℂ)*phase x (-R):=by
  unfold powc P phase freq;rw [log_exp,Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring

theorem markL (A B:ℂ)(n:ℕ)(t:ℝ):L A (B+n) t=L A B t*(sigmoid (-t):ℂ)^n:=by
  have sg:(sigmoid (-t):ℂ)=Complex.exp (Y t:ℂ):=by
    rw [←Complex.ofReal_exp,Y,exp_log (sub_pos.mpr (sigmoid_lt_one _)),sigmoid_neg]
  unfold L;rw [sg,←Complex.exp_natCast_mul,←Complex.exp_add];congr 1;ring

theorem gluelog (n:ℕ)(q:ℂ)(R t:ℝ):
    ((exp (-R*p₀):ℝ):ℂ)*(L ((p₀:ℂ)+q) (b₀+n) t*L b₀ ((p₀:ℂ)+q) (t+-R))=
    ((exp (-2*R):ℝ):ℂ)*damp n (2+q) R t:=by
  rw [markL];unfold damp shape
  have sl:(log (sigmoid t*sigmoid (R-t)))=X t+Y (t+-R):=by
    rw [log_mul (sigmoid_pos _).ne' (sigmoid_pos _).ne',show (R-t)= -(t+-R) by ring,sigmoid_neg];rfl
  unfold L powc;rw [sl,Complex.ofReal_exp,Complex.ofReal_exp]
  have H:((X t:ℂ)-(Y t:ℂ))=t:=by exact_mod_cast logit t
  have J:((X (t+-R):ℂ)-(Y (t+-R):ℂ))=(t:ℂ)-R:=by have F:=logit (t+-R);exact_mod_cast (show X (t+-R)-Y (t+-R)=t-R by linarith only [F])
  rw [show Complex.exp ((↑(X t):ℂ)*((p₀:ℂ)+q)+(↑(Y t):ℂ)*b₀)*(↑(sigmoid (-t)):ℂ)^n*
         Complex.exp ((↑(X (t+-R)):ℂ)*b₀+(↑(Y (t+-R)):ℂ)*((p₀:ℂ)+q))=
       (Complex.exp ((↑(X t):ℂ)*((p₀:ℂ)+q)+(↑(Y t):ℂ)*b₀)*
         Complex.exp ((↑(X (t+-R)):ℂ)*b₀+(↑(Y (t+-R)):ℂ)*((p₀:ℂ)+q)))*(↑(sigmoid (-t)):ℂ)^n by ring]
  simp only [←mul_assoc,←Complex.exp_add];congr 2;push_cast
  linear_combination -(4/3:ℂ)*H+(4/3:ℂ)*J

theorem outer_eq (n j:ℕ)(y:ℝ):
    outer n j y=Complex.Gamma (2-P y)^2*rise (2-P y) j*
      (Complex.Gamma (energy y)*Complex.Gamma (energy y+n)):=by
  unfold outer pair energy
  have hp:((2+p₀:ℝ):ℂ)+freq y=2+P y:=by unfold P;push_cast;ring
  have hpn:((2+p₀+n:ℝ):ℂ)+freq y=2+P y+n:=by unfold P;push_cast;ring
  have hbn:((b₀+j:ℝ):ℂ)-freq y=2-P y+j:=by rw [low];push_cast;ring
  rw [hp,hpn,←low,hbn,recurrent (z:=2-P y) (by rw [leg_re];norm_num)];ring

theorem row (n j:ℕ)(R V y:ℝ)(h:0<R):
    (∫x,input (basis n j) (y,x)*powc (exp (-R)) (P x)*powc V (P y-2))=
    ((exp (-2*R)*R:ℝ):ℂ)*(powc V (P y-2)*outer n j y*average n (energy y) R):=by
  let A:ℂ:=(p₀:ℂ)+P y
  have ap:0<A.re:=by unfold A;rw [Complex.add_re,Complex.ofReal_re,re_p];norm_num
  have bd:0<b₀+(n:ℝ):=by positivity
  have accum (x:ℝ):A+freq x=2-P (-(x+y)):=by unfold A;change _=_;rw [show (p₀:ℂ)+P y+freq x=P x+P y by unfold P;ring];linear_combination constraint x y
  let B (x:ℝ):=phase x (-R)*(Complex.Gamma (A+freq x)*Complex.Gamma ((b₀:ℂ)-freq x))*
       (Complex.Gamma (A+freq x)*Complex.Gamma (((b₀+n:ℝ):ℂ)-freq x))
  let C:=Complex.Gamma (2-P y)^2*rise (2-P y) j*powc V (P y-2)
  have eq (x:ℝ):input (basis n j) (y,x)*powc (exp (-R)) (P x)*powc V (P y-2)=
      C*((exp (-R*p₀):ℂ)*B x):=by
    unfold C B input basis
    simp only [phaseU,Prod.snd,Prod.fst];rw [accum,←low,show ((b₀+n:ℝ):ℂ)-freq x=(2-P x)+n by rw [low];push_cast;ring,
      recurrent (by rw [leg_re];norm_num)];ring
  have scale: (R:ℂ)*average n (energy y) R=∫t,damp n (energy y) R t:=by
    unfold average;rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr h),Complex.real_smul,Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr h.ne']
  simp_rw [eq];rw [integral_const_mul,integral_const_mul]
  have G:=ComplexBeta.glue (A:=A) ap (B:=b₀) (by norm_num) (D:=b₀+(n:ℝ)) bd (-R)
  change (∫x,B x)=_ at G
  simp only [Complex.ofReal_add,Complex.ofReal_natCast] at G;rw [G,Complex.ofReal_mul]
  have AB:A+(b₀:ℂ)=energy y:=by unfold energy A;push_cast;ring
  have ABn:A+((b₀:ℂ)+n)=energy y+n:=by rw [←AB];ring
  rw [AB,ABn,outer_eq]
  have Q (t:ℝ):(exp (-R*p₀):ℂ)*(L A ((b₀:ℂ)+n) t*L (b₀:ℂ) A (t+-R))=
      (exp (-2*R):ℂ)*damp n (energy y) R t:=gluelog n .. 
  have J:=integral_congr_ae (μ:=(volume:Measure ℝ)) (Filter.Eventually.of_forall Q);rw [integral_const_mul,integral_const_mul] at J
  unfold C;rw [←scale] at J;linear_combination (Complex.Gamma (2-P y)^2*rise (2-P y) j*powc V (P y-2)*
    (Complex.Gamma (energy y)*Complex.Gamma (energy y+n)))*J

#print axioms row
end AdS5CFT4.SUSY.Lightcone
