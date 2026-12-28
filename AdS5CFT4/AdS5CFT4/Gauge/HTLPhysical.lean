import AdS5CFT4.Gauge.HTLRetarded
import AdS5CFT4.Gauge.HTLThermalMeasure
import AdS5CFT4.Gauge.BackgroundColorTrace
import AdS5CFT4.Gauge.HTLActualAzimuth
/-! Physical weak-coupling leading hard-thermal-loop self energies. The raw
one-loop tensor/determinant input is Czajka--Mrówczyński arXiv:1203.1856,
Eqs.(47),(48),(56),(65); finite-color trace normalization, distribution
integrals, angular-response tensor and retarded boundary limit are independent.
Screening and plasma pole refer only to that truncation, not the full finite-T
screening spectrum or holographic strong-coupling poles. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval

def coeff(g T:ℝ)(N:ℕ):ℝ:=g^2*(N:ℝ)*hardMeasure T
def Pi00(g T:ℝ)(N:ℕ)(ω:ℂ)(k:ℝ):ℂ:=(coeff g T N:ℂ)*timeAngular ω k
def PiT(g T:ℝ)(N:ℕ)(ω:ℂ)(k:ℝ):ℂ:=-(coeff g T N:ℂ)*transAngular ω k

theorem physical_color {N:ℕ}(A B:Matrix (Fin N) (Fin N) ℂ)(h:Matrix.trace A=0)(j:ℂ)
    (H:Matrix.trace (A*B)=j/2):
    Matrix.trace (AdS5CFT4.Perturbative.AdjointBox.insertion A*AdS5CFT4.Perturbative.AdjointBox.insertion B)=(N:ℂ)*j:=by
  rw [AdS5CFT4.Gauge.Background.tracefree_bilinear A B h,H];ring

theorem actual_pi00 {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ){ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):
    Pi00 g T N ω k=(2*g^2*(N:ℝ)*T^2:ℝ)*(1-ω*logRatio ω k/(2*(k:ℂ))):=by
  rw [Pi00,time_exact p kp,r0_exact p kp,coeff,hard_measure Tp];push_cast;ring

theorem actual_piT {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ){ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):
    PiT g T N ω k=(g^2*(N:ℝ)*T^2:ℝ)*(ω^2/(k:ℂ)^2+(1-ω^2/(k:ℂ)^2)*ω*logRatio ω k/(2*(k:ℂ))):=by
  rw [PiT,trans_exact p kp,r0_exact p kp,coeff,hard_measure Tp];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr kp.ne'];ring

theorem static_debye {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ){k:ℝ}(kp:0<k):
    Tendsto (fun ε=>Pi00 g T N (freq 0 ε) k) (𝓝[>] (0:ℝ)) (𝓝 ((2*g^2*(N:ℝ)*T^2:ℝ):ℂ)):=by
  have R:=retarded_r0 kp (w:=0) (by linarith) kp
  have W:=freq_limit 0
  have T0:=((W.mul R).const_sub 1).const_mul ((2*g^2*(N:ℝ)*T^2:ℝ):ℂ)
  have E:Tendsto (fun ε=>(2*g^2*(N:ℝ)*T^2:ℝ)*(1-freq 0 ε*R0 (freq 0 ε) k)) (𝓝[>] (0:ℝ))
      (𝓝 ((2*g^2*(N:ℝ)*T^2:ℝ):ℂ)):=by simpa using T0
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h:0<ε)
  rw [actual_pi00 Tp g N (freq_pos 0 h) kp,r0_exact (freq_pos 0 h) kp];ring

theorem static_no_magnetic_mass (g T:ℝ)(N:ℕ){k:ℝ}(kp:0<k):
    Tendsto (fun ε=>PiT g T N (freq 0 ε) k) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have R:=retarded_r0 kp (w:=0) (by linarith) kp
  have W:=freq_limit 0
  have A:=((W.pow 2).sub_const ((k:ℂ)^2)).div_const ((k:ℂ)^2)
  have B:=(W.mul R).sub_const 1
  have J:=((A.mul B).sub_const 1).const_mul (-(coeff g T N:ℂ))
  have E:Tendsto (fun ε=>-(coeff g T N:ℂ)*(((freq 0 ε)^2-(k:ℂ)^2)/(k:ℂ)^2*(freq 0 ε*R0 (freq 0 ε) k-1)-1))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    convert J using 1 <;>simp [Complex.ofReal_ne_zero.mpr kp.ne']
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h:0<ε)
  rw [PiT,trans_exact (freq_pos 0 h) kp]

/-- At zero spatial momentum the selected transverse angular row is regular
for every nonzero frequency, including real positive ω, and directly gives
plasma frequency squared = m_D²/3. -/
def plasmaAngular(ω:ℂ):ℂ:=av (fun u=> (ω^2-0^2)/(2*ω^2)*(1-(u:ℂ)^2)-1)
theorem plasma_angular {ω:ℂ}(h:ω≠0):plasmaAngular ω= -(2/3):=by
  have E(u:ℝ):(ω^2-0^2)/(2*ω^2)*(1-(u:ℂ)^2)-1= -(1/2:ℂ)*(1+(u:ℂ)^2):=by
    field_simp [h];ring
  unfold plasmaAngular
  simp_rw [E]
  rw [av_mul,av_add (f:=fun _:ℝ=>(1:ℂ)) (g:=fun u:ℝ=>(u:ℂ)^2) continuous_const (Complex.continuous_ofReal.pow 2),av_const]
  have U:av (fun u=>(u:ℂ)^2)=1/3:=by
    unfold av;simp_rw [←Complex.ofReal_pow];rw [intervalIntegral.integral_ofReal,integral_pow];norm_num
  rw [U];norm_num

theorem plasma_frequency {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ){ω:ℂ}(h:ω≠0):
    -(coeff g T N:ℂ)*plasmaAngular ω=(2*g^2*(N:ℝ)*T^2/3:ℝ):=by
  rw [plasma_angular h,coeff,hard_measure Tp];push_cast;ring
#print axioms physical_color
#print axioms actual_pi00
#print axioms actual_piT
#print axioms static_debye
#print axioms static_no_magnetic_mass
theorem plasma_is_transverse_zero (ω:ℂ):transAngular ω 0=plasmaAngular ω:=by
  unfold transAngular plasmaAngular
  apply congrArg av
  funext u;unfold preTrans denom;push_cast;ring

theorem true_plasma_frequency {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ){ω:ℂ}(h:ω≠0):
    PiT g T N ω 0=(2*g^2*(N:ℝ)*T^2/3:ℝ):=by
  rw [PiT,plasma_is_transverse_zero,plasma_frequency Tp g N h]
#print axioms true_plasma_frequency
end AdS5CFT4.Gauge.HTL
