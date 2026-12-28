import AdS5CFT4.SUSY.CollinearVisibleModes
/-! Actual two-index interior sampling wedge for the collinear inverse.
The independent moment indices use rho(a_m)=qR exp(-m) and
rho(r_nm)=qL exp(-n-m), with qL=1/256,qR=1/4. The corresponding literal
cross-ratios satisfy r_nm<rho(a_m/2)<a_m; these are all within the
already verified physical near-crossed endpoint domains, not a
fictitious rectangular continuation beyond the physical contour. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone PositiveCrossing
open scoped Topology

def crossFromRho(u:ℝ):ℝ:=4*u/(1+u)^2
def leftRef:ℝ:=1/256
def rightRef:ℝ:=1/4
def sampleLeft(n m:ℕ):ℝ:=leftRef*Real.exp (-(n:ℝ)-(m:ℝ))
def sampleRight(m:ℕ):ℝ:=rightRef*Real.exp (-(m:ℝ))
def sampleX(n m:ℕ):ℝ:=crossFromRho (sampleLeft n m)
def sampleA(m:ℕ):ℝ:=crossFromRho (sampleRight m)

lemma actual_crossFromRho_unit(u:ℝ)(U:u∈UnitOpen):crossFromRho u∈UnitOpen:=by
  unfold crossFromRho
  have P:0<(1+u)^2:=by positivity [U.1]
  refine ⟨div_pos (by positivity [U.1]) P,(div_lt_one P).mpr ?_⟩
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr U.2.ne)]

lemma actual_crossFromRho_read(u:ℝ)(U:u∈UnitOpen):rho (crossFromRho u)=u:=by
  have H:0<1+u:=by linarith [U.1]
  have K:0≤(1-u)/(1+u):=div_nonneg (sub_nonneg.mpr U.2.le) H.le
  have E:1-crossFromRho u=((1-u)/(1+u))^2:=by unfold crossFromRho;field_simp [H.ne'];ring
  unfold rho
  rw [E,Real.sqrt_sq K]
  have N:0<1+(1-u)/(1+u):=by positivity
  field_simp [H.ne',N.ne'] <;> ring

lemma actual_crossFromRho_upper(u:ℝ)(U:u∈UnitOpen):crossFromRho u≤4*u:=by
  unfold crossFromRho
  exact div_le_self (by positivity [U.1]) (by nlinarith [U.1])

lemma actual_rho_lower(x:ℝ)(X:x∈UnitOpen):x/4≤rho x:=by
  rw [actual_radial X.2.le]
  have S:Real.sqrt (1-x)≤1:=by
    calc
      _≤Real.sqrt 1:=Real.sqrt_le_sqrt (by linarith [X.1])
      _=1:=Real.sqrt_one
  have P:0<(1+Real.sqrt (1-x))^2:=by positivity
  have Q:(1+Real.sqrt (1-x))^2≤4:=by nlinarith [Real.sqrt_nonneg (1-x)]
  exact div_le_div_of_nonneg_left X.1.le P Q

lemma actual_sampleLeft_unit(n m:ℕ):sampleLeft n m∈UnitOpen:=by
  unfold sampleLeft leftRef
  have E:Real.exp (-(n:ℝ)-(m:ℝ))≤1:=Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m])
  refine ⟨by positivity,?_⟩
  linarith

lemma actual_sampleRight_unit(m:ℕ):sampleRight m∈UnitOpen:=by
  unfold sampleRight rightRef
  have E:Real.exp (-(m:ℝ))≤1:=Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  refine ⟨by positivity,?_⟩
  linarith

lemma actual_sampleX_unit(n m:ℕ):sampleX n m∈UnitOpen:=actual_crossFromRho_unit _ (actual_sampleLeft_unit n m)
lemma actual_sampleA_unit(m:ℕ):sampleA m∈UnitOpen:=actual_crossFromRho_unit _ (actual_sampleRight_unit m)
lemma actual_sampleX_rho(n m:ℕ):rho (sampleX n m)=sampleLeft n m:=actual_crossFromRho_read _ (actual_sampleLeft_unit n m)
lemma actual_sampleA_rho(m:ℕ):rho (sampleA m)=sampleRight m:=actual_crossFromRho_read _ (actual_sampleRight_unit m)

theorem actual_sample_endpoint_wedge(n m:ℕ):
    sampleA m/2∈UnitOpen ∧ sampleA m/2<sampleA m ∧ sampleX n m∈Ioo 0 (rho (sampleA m/2)):=by
  have A:=actual_sampleA_unit m
  have B:sampleA m/2∈UnitOpen:=⟨by linarith [A.1],by linarith [A.2]⟩
  have X:=actual_sampleX_unit n m
  refine ⟨B,by linarith [A.1],X.1,?_⟩
  have V:=actual_crossFromRho_upper _ (actual_sampleLeft_unit n m)
  have L:=actual_rho_lower _ B
  have R:=radial_le_source A
  rw [actual_sampleA_rho] at R
  have E:sampleLeft n m≤sampleRight m/64:=by
    unfold sampleLeft sampleRight leftRef rightRef
    have P:Real.exp (-(n:ℝ)-(m:ℝ))≤Real.exp (-(m:ℝ)):=Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  change sampleX n m≤4*sampleLeft n m at V
  linarith [(actual_sampleRight_unit m).1]

#print axioms actual_crossFromRho_read
#print axioms actual_sample_endpoint_wedge
end AdS5CFT4.SUSY.CollinearVisible
