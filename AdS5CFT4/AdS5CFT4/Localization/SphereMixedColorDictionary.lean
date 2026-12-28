import AdS5CFT4.Localization.SphereMixedVariance
import AdS5CFT4.Localization.SphereComplexColor
/-! # Physical two-source normalization and finite-SU(N) mixed J=2 bridge
Use the actual measured same-circle free variance and separated
local-to-circle period to choose the real/complex Gaussian sources.
The complete colour-coordinate moment formula holds for each
integer local charge J. For the physical adjoint colour dimension
D=N²−1, the actual local quadratic trace and normalized ordered
Wilson second term yield the exact finite-rank two-rung coefficient,
including the sign of i*F and the complementary face dependence.
No non-Abelian higher-loop protection or full complex matrix
integral contour equivalence is inferred.
-/
open Real Set
noncomputable section
namespace AdS5CFT4.Localization.SphereMixedColorDictionary
open SphereMixedVariance SphereComplexGaussian SphereComplexMoment
open SphereWilsonPeriod

def sourceA(g a:ℝ):ℝ:=Real.sqrt (variance g a)
def sourceB(g a b s:ℝ):ℝ:=mixedAmp g a b s/sourceA g a

theorem positive {g a:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π):0<variance g a:=by
  rw [variance_actual A0]
  have S:0<sin a:=sin_pos_of_pos_of_lt_pi A0.1 A0.2
  positivity

theorem source_exact {g a b s:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π):
    (sourceA g a)^2=variance g a ∧ sourceA g a*sourceB g a b s=mixedAmp g a b s:=by
  have P:=positive G A0
  have H:0<sourceA g a:=Real.sqrt_pos.2 P
  constructor
  · exact Real.sq_sqrt P.le
  · unfold sourceB
    field_simp [H.ne']

theorem actual_source_mgf {g a b s:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π)(r t:ℂ):
    joint (sourceA g a) (sourceB g a b s) r t=
      Complex.exp ((variance g a:ℂ)*r^2/2+Complex.I*(mixedAmp g a b s:ℂ)*r*t):=by
  rw [true_joint]
  have A:((sourceA g a:ℝ):ℂ)^2=(variance g a:ℂ):=by exact_mod_cast (source_exact G A0 (b:=b) (s:=s)).1
  have B:(sourceA g a:ℂ)*(sourceB g a b s:ℂ)=(mixedAmp g a b s:ℂ):=by exact_mod_cast (source_exact G A0).2
  have E:(r*(sourceA g a:ℂ))^2/2+Complex.I*(sourceA g a:ℂ)*(sourceB g a b s:ℂ)*r*t=
      (variance g a:ℂ)*r^2/2+Complex.I*(mixedAmp g a b s:ℂ)*r*t:=by
    rw [mul_pow,A,mul_assoc Complex.I,B]
    ring
  rw [E]

theorem local_source_moment {g a b s:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π)(r:ℂ)(J:ℕ):
    localMoment (sourceA g a) (sourceB g a b s) r J=
      (Complex.I*(mixedAmp g a b s:ℂ)*r)^J*Complex.exp ((variance g a:ℂ)*r^2/2):=by
  rw [true_mixed_moment]
  have A:(sourceA g a:ℂ)^2=(variance g a:ℂ):=by exact_mod_cast (source_exact G A0 (b:=b) (s:=s)).1
  have B:(sourceA g a:ℂ)*(sourceB g a b s:ℂ)=(mixedAmp g a b s:ℂ):=by exact_mod_cast (source_exact G A0).2
  rw [show Complex.I*(sourceA g a:ℂ)*(sourceB g a b s:ℂ)=Complex.I*(mixedAmp g a b s:ℂ) by rw [mul_assoc,B],
    show (r*(sourceA g a:ℂ))^2=(variance g a:ℂ)*r^2 by rw [mul_pow,A];ring]


def leading(N:ℕ)(g a b s:ℝ):ℂ:=
  SphereComplexColor.leading N (sourceA g a) (sourceB g a b s)

theorem actual_finite_colour {N:ℕ}(N0:0<N){g a b s:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π):
    leading N g a b s= -(((N:ℂ)^2-1)/(4*(N:ℂ)))*(mixedAmp g a b s:ℂ)^2:=by
  rw [leading,SphereComplexColor.leading_colour N0,(source_exact G A0).2]

theorem inside_finite_colour {N:ℕ}(N0:0<N){g a b s:ℝ}(G:0<g)
    (A0:a∈Ioo (0:ℝ) π)(B0:b∈Icc (0:ℝ) π)(H:cos a<cos b):
    leading N g a b s= -(((N:ℂ)^2-1)/(N:ℂ))*(g:ℂ)^2*(south a:ℂ)^2/(4*(Real.pi:ℂ))^4:=by
  rw [actual_finite_colour N0 G A0,mixedAmp_inside (Ioo_subset_Icc_self A0) B0 H]
  push_cast
  ring

theorem outside_finite_colour {N:ℕ}(N0:0<N){g a b s:ℝ}(G:0<g)
    (A0:a∈Ioo (0:ℝ) π)(B0:b∈Icc (0:ℝ) π)(H:cos b<cos a):
    leading N g a b s= -(((N:ℂ)^2-1)/(N:ℂ))*(g:ℂ)^2*(north a:ℂ)^2/(4*(Real.pi:ℂ))^4:=by
  rw [actual_finite_colour N0 G A0,mixedAmp_outside (Ioo_subset_Icc_self A0) B0 H]
  push_cast
  ring

#print axioms actual_source_mgf
#print axioms local_source_moment
#print axioms inside_finite_colour
#print axioms outside_finite_colour
end AdS5CFT4.Localization.SphereMixedColorDictionary
