import AdS5CFT4.SUSY.D5WilsonSourceVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Actual antisymmetric Wilson D5 κ in the source's Lorentzian
AdS2×S4 fibration. The calibrated electric field β=cosθ is
derived as a necessary as well as sufficient condition on any
nonzero source KSE seed, using the actual λ1Γ3 condition.
No D5 action/matrix-model integral, harmonic completeness or
quantum Wilson expectation identity is duplicated.
-/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.D5Wilson

def cHalf(θ:ℝ):ℂ:=(cos (θ/2):ℝ)
def sHalf(θ:ℝ):ℂ:=(sin (θ/2):ℝ)
def rot(θ:ℝ)(v:V):V:=cHalf θ • v-sHalf θ • B v
def back(θ:ℝ)(v:V):V:=cHalf θ • v+sHalf θ • B v
lemma c2_add_s2(θ:ℝ):cHalf θ^2+sHalf θ^2=1:=by
 unfold cHalf sHalf;exact_mod_cast Real.cos_sq_add_sin_sq (θ/2)
lemma c2_sub_s2(θ:ℝ):cHalf θ^2-sHalf θ^2=(cos θ:ℂ):=by
 unfold cHalf sHalf
 exact_mod_cast (show cos (θ/2)^2-sin (θ/2)^2=cos θ by
  calc
   _=2*cos (θ/2)^2-1:=by nlinarith [Real.cos_sq_add_sin_sq (θ/2)]
   _=cos (2*(θ/2)):=(Real.cos_two_mul (θ/2)).symm
   _=_:=by rw [show (2:ℝ)*(θ/2)=θ by ring])
lemma c2s(θ:ℝ):2*cHalf θ*sHalf θ=(sin θ:ℂ):=by
 unfold cHalf sHalf
 exact_mod_cast (show 2*cos (θ/2)*sin (θ/2)=sin θ by
  calc
   _=2*sin (θ/2)*cos (θ/2):=by ring
   _=sin (2*(θ/2)) := (Real.sin_two_mul (θ/2)).symm
   _=_:=by rw [show (2:ℝ)*(θ/2)=θ by ring])


lemma back_rot(θ:ℝ)(v:V):back θ (rot θ v)=v:=by
 unfold back rot
 rw [map_sub,map_smul,map_smul,B2]
 calc
  _=(cHalf θ^2+sHalf θ^2) • v:=by module
  _=_:=by rw [c2_add_s2,one_smul]
lemma rot_back(θ:ℝ)(v:V):rot θ (back θ v)=v:=by
 unfold rot back
 rw [map_add,map_smul,map_smul,B2]
 calc
  _=(cHalf θ^2+sHalf θ^2) • v:=by module
  _=_:=by rw [c2_add_s2,one_smul]
lemma back_inj(θ:ℝ):Function.Injective (back θ):=by
 intro a b E
 have F:=congrArg (rot θ) E
 simpa only [rot_back] using F
lemma back_smul(θ:ℝ)(z:ℂ)(v:V):back θ (z • v)=z • back θ v:=by
 unfold back;rw [map_smul];module
lemma BQ(v:V):B (Q v)= -A v:=by rw [←BA,B2]
def positiveRaw(β:ℝ)(v:V):V:=A v+(β:ℂ) • B v

theorem angular_conjugation(θ β:ℝ)(v:V):
 back θ (positiveRaw β (rot θ v))=
 (cos θ:ℂ) • A v+(sin θ:ℂ) • Q v+(β:ℂ) • B v:=by
 unfold back positiveRaw rot
 simp only [map_add,map_sub,map_smul,AB,BA,B2,BQ,map_neg]
 calc
  _=(cHalf θ^2-sHalf θ^2) • A v+(2*cHalf θ*sHalf θ) • Q v+
       ((β:ℂ)*(cHalf θ^2+sHalf θ^2)) • B v:=by module
  _=_:=by rw [c2_sub_s2,c2s,c2_add_s2,mul_one]

def electricNorm(β:ℝ):ℝ:=√(1-β^2)
def kappa(β:ℝ)(v:V):V:=((electricNorm β:ℂ)⁻¹) • sourceRaw β v
lemma norm_pos{β:ℝ}(hβ:|β|<1):0<electricNorm β:=by
 obtain ⟨L,U⟩:=abs_lt.mp hβ
 have H:0<(1-β)*(1+β):=mul_pos (by linarith) (by linarith)
 exact Real.sqrt_pos.mpr (by nlinarith)
lemma kappa_equation(θ β:ℝ)(hβ:|β|<1)(v:V):
 kappa β (rot θ v)= -(rot θ v)↔
 (cos θ:ℂ) • A v+(sin θ:ℂ) • Q v+(β:ℂ) • B v=(electricNorm β:ℂ) • v:=by
 have dNZ:(electricNorm β:ℂ)≠0:=by exact_mod_cast (norm_pos hβ).ne'
 unfold kappa
 rw [source_reduced,smul_neg,neg_inj]
 change ((electricNorm β:ℂ)⁻¹) • positiveRaw β (rot θ v)=rot θ v↔ _
 constructor
 · intro H
   have H':positiveRaw β (rot θ v)=(electricNorm β:ℂ) • rot θ v:=by
    have E:=congrArg (fun w:V=>(electricNorm β:ℂ) • w) H
    simpa only [smul_smul,mul_inv_cancel₀ dNZ,one_smul] using E
   have E:=congrArg (back θ) H'
   rwa [angular_conjugation,back_smul,back_rot] at E
 · intro H
   have E:positiveRaw β (rot θ v)=(electricNorm β:ℂ) • rot θ v:=by
    apply back_inj θ
    rwa [angular_conjugation,back_smul,back_rot]
   rw [E,smul_smul,inv_mul_cancel₀ dNZ,one_smul]

lemma A_from_Q(v:V)(h:Q v=v):B v= -A v:=by
 have E:=congrArg A (AB v)
 rwa [A2,map_neg,h] at E
lemma B_nonzeroA(v:V)(hv:v≠0):A v≠0:=by
 intro A0
 apply hv
 rw [←A2 v,A0,map_zero]

theorem actual_D5_projection(θ β:ℝ)(hθ:0<θ)(hθπ:θ<π)(hβ:|β|<1)(v:V)
 (hv:v≠0)(H:admissible v):
 kappa β (rot θ v)= -(rot θ v)↔β=cos θ ∧ Q v=v:=by
 have hs:0<sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ hθπ
 have hd:0<electricNorm β:=norm_pos hβ
 rw [kappa_equation θ β hβ v]
 constructor
 · intro E
   have Vs:S3 v=v:=H.2.2.1
   have F:=congrArg S3 E
   simp only [map_add,map_smul,S3A,S3B,S3Q,Vs] at F
   have evenEq:(sin θ:ℂ) • Q v=(electricNorm β:ℂ) • v:=by
    have G:(2:ℂ) • ((sin θ:ℂ) • Q v-(electricNorm β:ℂ) • v)=0:=by
     calc
      _=((cos θ:ℂ) • A v+(sin θ:ℂ) • Q v+(β:ℂ) • B v)+
        ((cos θ:ℂ) • (-A v)+(sin θ:ℂ) • Q v+(β:ℂ) • (-B v))-
         (2:ℂ) • ((electricNorm β:ℂ) • v):=by module
      _=0:=by rw [E,F];module
    exact sub_eq_zero.mp ((smul_eq_zero.mp G).resolve_left (by norm_num))
   have evenFlip:=congrArg Q evenEq
   rw [map_smul,Q2,map_smul] at evenFlip
   have sameSq:((sin θ:ℂ)^2) • v=((electricNorm β:ℂ)^2) • v:=by
    calc
     _=(sin θ:ℂ) • ((sin θ:ℂ) • v):=by module
     _=(sin θ:ℂ) • ((electricNorm β:ℂ) • Q v):=by rw [evenFlip]
     _=(electricNorm β:ℂ) • ((sin θ:ℂ) • Q v):=by module
     _=_:=by rw [evenEq];module
   have hSq:(sin θ:ℂ)^2-(electricNorm β:ℂ)^2=0:=by
    have Z:((sin θ:ℂ)^2-(electricNorm β:ℂ)^2) • v=0:=by rw [sub_smul,sameSq,sub_self]
    exact (smul_eq_zero.mp Z).resolve_right hv
   have hSqR:(sin θ)^2-(electricNorm β)^2=0:=by exact_mod_cast hSq
   have dEq:sin θ=electricNorm β:=by
    have E0:(sin θ-electricNorm β)*(sin θ+electricNorm β)=0:=by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp E0).resolve_right (add_pos hs hd).ne')
   have hQ:Q v=v:=by
    rw [←dEq] at evenEq
    exact smul_right_injective V (by exact_mod_cast hs.ne':(sin θ:ℂ)≠0) evenEq
   have hB:=A_from_Q v hQ
   have Hβ:((cos θ:ℂ)-(β:ℂ)) • A v=0:=by
    calc
     _=((cos θ:ℂ) • A v+(sin θ:ℂ) • Q v+(β:ℂ) • B v)-
       (electricNorm β:ℂ) • v:=by rw [hQ,hB,←dEq];module
     _=0:=by rw [E,sub_self]
   have e:cos θ=β:=by exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp Hβ).resolve_right (B_nonzeroA v hv))
   exact ⟨e.symm,hQ⟩
 · rintro ⟨rfl,hQ⟩
   have dEq:electricNorm (cos θ)=sin θ:=by
    unfold electricNorm
    rw [show 1-cos θ^2=sin θ^2 by nlinarith [Real.cos_sq_add_sin_sq θ],Real.sqrt_sq hs.le]
   rw [A_from_Q v hQ,hQ,dEq]
   module

#print axioms angular_conjugation
#print axioms actual_D5_projection
end AdS5CFT4.SUSY.D5Wilson
