import AdS5CFT4.Gauge.TensorMomentumStability
/-! Exact optical Schrödinger potential at nonzero spatial momentum.
The extra k² f term is not guessed from a zero-momentum potential:
the field/canonical transformation with both differential rows is
carried out. The actual horizon density remains bounded on closed bands. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open scoped ComplexConjugate Topology
def tensorV (k s:ℝ):ℝ:=pot s+k^2*black s
def tensorDensity (k:ℝ) (B:Band) (t:ℝ):ℝ:=dens B t+k^2*width B
theorem tensor_potential_pos (k:ℝ) {s:ℝ} (p:s∈exterior):
    0<tensorV k s:=by
  have f:=bpos ⟨p.1.le,p.2⟩
  unfold tensorV pot
  exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (mul_pos (by norm_num) f) (by positivity)) (mul_pos (by norm_num) (pow_pos p.1 _))) (mul_nonneg (sq_nonneg _) f.le)
theorem tensor_density (k:ℝ) (B:Band) (t:ℝ):
    0≤tensorDensity k B t ∧ tensorDensity k B t≤(24+k^2)*width B:=by
  obtain ⟨a,b⟩:=RealFrequency.density B t
  constructor
  · exact add_nonneg a (mul_nonneg (sq_nonneg _) (width_pos B).le)
  · unfold tensorDensity;linarith
theorem tensor_density_exact (k:ℝ) (B:Band) {t:ℝ} (p:t∈Ioo (0:ℝ) 1):
    tensorDensity k B t=tensorV k (rad B t)*speed B t:=by
  have f:=bpos ⟨(rad_interior B p.2).1.le,(rad_interior B p.2).2⟩
  unfold tensorDensity tensorV speed
  rw [density_optical B p]
  field_simp [f.ne'] <;>ring
def fromOptical (B:Band) (U V:ℝ→ℂ) (t:ℝ):UP:=
  ((scale B t:ℂ)*U t,(invScale B t:ℂ)*V t+(mix B t:ℂ)*U t)
theorem transform_optical_tensor {q:ℂ} (k:ℝ) (B:Band) (U V:ℝ→ℂ) {t:ℝ} (p:t∈Ioo (0:ℝ) 1)
    (a:HasDerivAt U ((speed B t:ℂ)*V t) t)
    (b:HasDerivAt V ((speed B t:ℂ)*((tensorV k (rad B t):ℂ)+q^2)*U t) t):
    HasDerivAt (fromOptical B U V) ((width B:ℝ) • canonicalRow q k (rad B t) (fromOptical B U V t)) t:=by
  obtain ⟨_,A,C,E,F⟩:=transform_identities B p
  have aa:(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast A
  have cc:(scaleT B t:ℂ)=(speed B t:ℂ)*(rad B t:ℂ)^3*(mix B t:ℂ):=by exact_mod_cast C
  have ee:-(scaleT B t:ℂ)/(scale B t:ℂ)^2+(mix B t:ℂ)*(speed B t:ℂ)=0:=by exact_mod_cast E
  have ff:(invScale B t:ℂ)*(speed B t:ℂ)*(pot (rad B t):ℂ)+(mixT B t:ℂ)=0:=by exact_mod_cast F
  have r:(rad B t:ℂ)≠0:=ofReal_ne_zero.mpr (rad_interior B p.2).1.ne'
  have f:(black (rad B t):ℂ)≠0:=ofReal_ne_zero.mpr (bpos ⟨(rad_interior B p.2).1.le,(rad_interior B p.2).2⟩).ne'
  have v:(invScale B t:ℂ)=(scale B t:ℂ)/(rad B t:ℂ)^3:=(eq_div_iff (pow_ne_zero _ r)).mpr (by linear_combination aa)
  have K:(speed B t:ℂ)=(width B:ℂ)/(black (rad B t):ℂ):=by unfold speed;push_cast;rfl
  apply ((((scale_d B p).ofReal_comp).mul a).prodMk ((((invScale_d B p).ofReal_comp).mul b).add (((mix_d B p).ofReal_comp).mul a))).congr_deriv
  unfold canonicalRow fromOptical
  ext1 <;>simp only [Prod.fst,Prod.snd,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
  · push_cast;rw [cc,K]
    field_simp [f] <;>linear_combination -((width B:ℂ)*V t)*aa
  · unfold tensorV;push_cast
    have e :
      -(scaleT B t:ℂ)/(scale B t:ℂ)^2*V t+
        (invScale B t:ℂ)*((speed B t:ℂ)*((pot (rad B t):ℂ)+(k:ℂ)^2*(black (rad B t):ℂ)+q^2)*U t)+
        ((mixT B t:ℂ)*U t+(mix B t:ℂ)*((speed B t:ℂ)*V t))=
      (q^2+(k:ℂ)^2*(black (rad B t):ℂ))*(speed B t:ℂ)*(invScale B t:ℂ)*U t:=by
      linear_combination (V t)*ee+(U t)*ff
    rw [e,v,K]
    field_simp [r,f] <;>ring
#print axioms tensor_potential_pos
#print axioms transform_optical_tensor
end AdS5CFT4.Gauge.TensorMomentum

