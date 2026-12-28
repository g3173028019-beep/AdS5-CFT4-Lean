import AdS5CFT4.Protected.GlobalExcitedFockStates
/-! Actual wavefunction coefficients in the normalized scalar
two-particle pair-annihilation Gram. The ratio to the measured
ground pair profile contains the actual first radial Jacobi
polynomial and the full angular singlet sum. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Complex MvPolynomial Finset MeasureTheory
open AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (S3 area3 unit3_area)
open scoped ComplexConjugate

def radialFactor(L Δ:ℝ):ℝ:=(area3.real Set.univ*measuredKGnorm L Δ 0 1)⁻¹
def vectorFactor(L Δ:ℝ):ℝ:=(measuredKGnorm L Δ 1 0)⁻¹

def v0(L Δ x:ℝ):ℝ:=normalizedMode L Δ x
def vR(L Δ x:ℝ):ℝ:=sqrt (radialFactor L Δ)*mode Δ 0 1 x
def vV(L Δ x:ℝ)(s:S3)(i:Fin 4):ℝ:=sqrt (vectorFactor L Δ)*mode Δ 1 0 x*vectorHarmonic s i

def fullModes(L Δ x:ℝ)(s:S3):I6→ℝ:=Fin.cases (v0 L Δ x) (Fin.cases (vR L Δ x) (vV L Δ x s))
@[simp] lemma mode_zero(L Δ x:ℝ)(s:S3):fullModes L Δ x s 0=v0 L Δ x:=rfl
@[simp] lemma mode_radial(L Δ x:ℝ)(s:S3):fullModes L Δ x s 1=vR L Δ x:=rfl
@[simp] lemma mode_vector(L Δ x:ℝ)(s:S3)(i:Fin 4):fullModes L Δ x s (vecSlot i)=vV L Δ x s i:=rfl

lemma groundFactor_pos{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):0<normFactor L Δ:=by
 rw [actual_norm_factor hL hΔ]
 have H:0<Δ-1:=by linarith
 positivity

lemma radialFactor_ratio{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):
 radialFactor L Δ=(2*Δ/(Δ-1))*normFactor L Δ:=by
 unfold radialFactor
 rw [radial_one_norm hL hΔ,unit3_area,actual_norm_factor hL hΔ]
 have J:0<Δ:=by linarith
 field_simp [hL.ne',pi_ne_zero,J.ne',show Δ-1≠0 by linarith]

lemma vectorFactor_read{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):
 vectorFactor L Δ=Δ*(Δ-1)/(2*L^3):=by
 unfold vectorFactor
 rw [angular_one_norm hL hΔ,inv_div]

theorem radial_mode_ratio{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ):
 vR L Δ x=sqrt (2*Δ/(Δ-1))*(1-(Δ+1)*x/2)*v0 L Δ x:=by
 have A:0≤2*Δ/(Δ-1):=by
  exact div_nonneg (by linarith) (by linarith)
 unfold vR v0 normalizedMode
 rw [radialFactor_ratio hL hΔ,sqrt_mul A,radial_one_mode,literal_ground_power hΔ]
 ring

theorem vector_mode_squares{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:0≤x)(s:S3):
 (∑i:Fin 4,(vV L Δ x s i)^2)=2*Δ*x*(v0 L Δ x)^2:=by
 have H:0<Δ:=by linarith
 have J:0<Δ-1:=by linarith
 unfold vV
 rw [vectorFactor_read hL hΔ,angular_one_mode]
 have X:(x^(1/2:ℝ))^2=x:=by rw [←Real.sqrt_eq_rpow,sq_sqrt hx]
 simp_rw [mul_pow,sq_sqrt (by positivity : 0≤Δ*(Δ-1)/(2*L^3)),X]
 rw [←mul_sum,vector_singlet]
 unfold v0 normalizedMode
 rw [literal_ground_power hΔ,mul_pow,sq_sqrt (groundFactor_pos hL hΔ).le,actual_norm_factor hL hΔ]
 field_simp [pi_ne_zero,hL.ne']
 ring

def profileA(Δ x:ℝ):ℝ:=sqrt (Δ/(Δ-1))*(2-(Δ+1)*x)
def profileB(Δ x:ℝ):ℝ:=Δ*x
def groundAmplitude(L Δ x:ℝ):ℝ:=sqrt 2*(v0 L Δ x)^2

theorem actual_spatial_pair_profiles{L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:0≤x)(s:S3):
 pairLower (fullModes L Δ x s) AState=C ((groundAmplitude L Δ x*profileA Δ x:ℝ):ℂ)∧
 pairLower (fullModes L Δ x s) BState=C ((groundAmplitude L Δ x*profileB Δ x:ℝ):ℂ)∧
 pairLower (fullModes L Δ x s) groundPair=C ((groundAmplitude L Δ x:ℝ):ℂ):=by
 obtain ⟨A,B,G⟩:=actual_pair_annihilators (fullModes L Δ x s)
 simp only [mode_zero,mode_radial,mode_vector] at A B G
 have H:0≤Δ/(Δ-1):=div_nonneg (by linarith) (by linarith)
 have E:sqrt (2*Δ/(Δ-1))=sqrt 2*sqrt (Δ/(Δ-1)):=by
  rw [show 2*Δ/(Δ-1)=2*(Δ/(Δ-1)) by ring,sqrt_mul (by norm_num)]
 have K:sqrt 8=2*sqrt 2:=by rw [show (8:ℝ)=4*2 by norm_num,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
 have Q:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
 have Ar:2*v0 L Δ x*vR L Δ x=groundAmplitude L Δ x*profileA Δ x:=by
   rw [radial_mode_ratio hL hΔ,E]
   unfold groundAmplitude profileA
   ring
 have Br:2*(sqrt 8)⁻¹*(∑i:Fin 4,(vV L Δ x s i)^2)=groundAmplitude L Δ x*profileB Δ x:=by
   rw [K,vector_mode_squares hL hΔ hx]
   unfold groundAmplitude profileB
   field_simp [show sqrt (2:ℝ)≠0 by positivity]
   rw [Q]
 have Gr:2*(sqrt 2)⁻¹*(v0 L Δ x)^2=groundAmplitude L Δ x:=by
   unfold groundAmplitude
   field_simp [show sqrt (2:ℝ)≠0 by positivity]
   rw [Q]
 constructor
 · rw [A]
   congr 1
   exact_mod_cast Ar
 constructor
 · rw [B]
   congr 1
   exact_mod_cast Br
 · rw [G]
   congr 1
   exact_mod_cast Gr

#print axioms radial_mode_ratio
#print axioms vector_mode_squares
#print axioms actual_spatial_pair_profiles
end AdS5CFT4.Protected.GlobalQuartic.Excited
