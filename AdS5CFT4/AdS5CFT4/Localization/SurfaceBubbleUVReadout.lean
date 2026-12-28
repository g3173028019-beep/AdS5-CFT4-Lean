import AdS5CFT4.Localization.SurfaceBubbleUVHarmonic
import AdS5CFT4.Localization.SurfaceGauge
/-! Read the independently derived geometric moments with the
named physical input (0805.4199 Eq.4.17 and 4.32: normalized
KK/HoloRenorm response). The algebraic comparison uses the actual
Levi block singular matrix, not the re-insertion of Eq.4.33. -/
noncomputable section
open Finset Real Complex
namespace AdS5CFT4.Localization.SurfaceBubbleUV
variable {m:ℕ}

def read20(N:ℝ)(a X Y:Fin m → ℝ):ℝ:=
    (N/2*(2*Real.sqrt 8/3))*(4*Real.sqrt 3*coeff20 a X Y/8)
def read22(N:ℝ)(a X Y:Fin m → ℝ):ℂ:=
    ((N/2*(2*Real.sqrt 8/3):ℝ):ℂ)*(6*coeff22 a X Y/8)
def read31(N:ℝ)(a X Y:Fin m → ℝ):ℂ:=
    ((3*N/(2*Real.sqrt 6):ℝ):ℂ)*(8*((Real.sqrt (3:ℝ):ℂ))*coeff31 a X Y/12)
def read33(N:ℝ)(a X Y:Fin m → ℝ):ℂ:=
    ((3*N/(2*Real.sqrt 6):ℝ):ℂ)*(8*((Real.sqrt (2:ℝ):ℂ))*coeff33 a X Y/12)

lemma sq2:(Real.sqrt (2:ℝ))^2=2:=sq_sqrt (by norm_num)
lemma sq3:(Real.sqrt (3:ℝ))^2=3:=sq_sqrt (by norm_num)
lemma sq8:(Real.sqrt (8:ℝ))=2*Real.sqrt 2:=by
  rw [show (8:ℝ)=4*2 by norm_num,sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num
lemma sqrt23:Real.sqrt (2:ℝ)*Real.sqrt 3=Real.sqrt 6:=by rw [←sqrt_mul (by norm_num : (0:ℝ)≤2)];norm_num
lemma sqrt6_sq:(Real.sqrt (6:ℝ))^2=6:=sq_sqrt (by norm_num)

theorem read20_simple(N:ℝ)(a X Y:Fin m → ℝ):
    read20 N a X Y=2*N/Real.sqrt 6*coeff20 a X Y:=by
  calc
    _=N*Real.sqrt 6/3*coeff20 a X Y:=by
      unfold read20
      rw [sq8,←sqrt23]
      ring
    _=_:=by
      field_simp [show Real.sqrt (6:ℝ) ≠ 0 by positivity]
      linear_combination N*coeff20 a X Y*sqrt6_sq

theorem read22_simple(N:ℝ)(a X Y:Fin m → ℝ):
    read22 N a X Y=N/((Real.sqrt (2:ℝ):ℂ))*coeff22 a X Y:=by
  have S:(Real.sqrt (2:ℝ):ℂ)^2=2:=by exact_mod_cast sq2
  unfold read22
  rw [sq8]
  push_cast
  field_simp [show (Real.sqrt (2:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
  ring_nf
  rw [S]
  ring

theorem read31_simple(N:ℝ)(a X Y:Fin m → ℝ):
    read31 N a X Y=N/((Real.sqrt (2:ℝ):ℂ))*coeff31 a X Y:=by
  unfold read31
  rw [←sqrt23]
  push_cast
  field_simp [show (Real.sqrt (2:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne',
    show (Real.sqrt (3:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne']
  <;>ring

theorem read33_simple(N:ℝ)(a X Y:Fin m → ℝ):
    read33 N a X Y=N/((Real.sqrt (3:ℝ):ℂ))*coeff33 a X Y:=by
  unfold read33
  rw [←sqrt23]
  push_cast
  field_simp [show (Real.sqrt (2:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne',
    show (Real.sqrt (3:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne']
  <;>ring

def CPOcharged(n:Fin m → ℕ)(b:Fin m → ℂ)(J:ℕ)(s:ℝ)(z:ℂ):ℂ:=
    ((Real.sqrt 2/s:ℝ):ℂ)^J*Matrix.trace ((SurfaceGauge.phi n b z)^J)/(Real.sqrt (J:ℝ):ℂ)

theorem actual_charged(n:Fin m → ℕ)(b:Fin m → ℂ)(J:ℕ)(s:ℝ)(z:ℂ)(H:0<J)(S:0<s)(Z:z ≠ 0):
    CPOcharged n b J s z=
      (∑i:Fin m,(n i:ℂ)*(b i/(s:ℂ))^J)/((Real.sqrt (J:ℝ):ℂ)*z^J):=by
  have U:(Real.sqrt (2:ℝ):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'
  unfold CPOcharged
  rw [SurfaceGauge.chiral]
  push_cast
  rw [mul_sum,Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp only [div_pow,mul_pow]
  field_simp [U,Z,show (s:ℂ)≠0 by exact_mod_cast S.ne',
    show (Real.sqrt (J:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by exact_mod_cast H : 0<(J:ℝ))).ne']
  <;>ring

theorem charged2_dictionary(n:Fin m → ℕ)(b:Fin m → ℂ)(N s:ℝ)(a X Y:Fin m → ℝ)
    {z:ℂ}(S:0<s)(NN:0<N)(Z:z ≠ 0)(W:∀i,(a i)^2=(n i:ℝ)/N)(C:∀i,zz (X i) (Y i)=b i/(s:ℂ)):
    read22 N a X Y/z^2=CPOcharged n b 2 s z:=by
  rw [read22_simple,actual_charged n b 2 s z (by omega) S Z]
  unfold coeff22
  simp_rw [W,C]
  push_cast
  simp_rw [mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast NN.ne',Z,show (s:ℂ)≠0 by exact_mod_cast S.ne']
  <;>ring

theorem charged3_dictionary(n:Fin m → ℕ)(b:Fin m → ℂ)(N s:ℝ)(a X Y:Fin m → ℝ)
    {z:ℂ}(S:0<s)(NN:0<N)(Z:z ≠ 0)(W:∀i,(a i)^2=(n i:ℝ)/N)(C:∀i,zz (X i) (Y i)=b i/(s:ℂ)):
    read33 N a X Y/z^3=CPOcharged n b 3 s z:=by
  rw [read33_simple,actual_charged n b 3 s z (by omega) S Z]
  unfold coeff33
  simp_rw [W,C]
  push_cast
  simp_rw [mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast NN.ne',Z,show (s:ℂ)≠0 by exact_mod_cast S.ne']
  <;>ring

#print axioms read20_simple
#print axioms charged2_dictionary
#print axioms charged3_dictionary
end AdS5CFT4.Localization.SurfaceBubbleUV
