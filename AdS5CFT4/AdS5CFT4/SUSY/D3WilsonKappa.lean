import AdS5CFT4.SUSY.D3WilsonCoefficient
import AdS5CFT4.SUSY.D5WilsonKappa
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! The symmetric Wilson D3 branch at θ=0, positive electric
orientation, AdS₂×S² with u>0. Source hep-th/0603208
Eq.2.9, 2.16–2.17 inputs are the reduced physical matrices/ODE,
not the final projection. Derive both the calibrated u/α
relation and the *same* Q seed condition as the antisymmetric
D5 and the oriented F1, for every nonzero admissible seed.
-/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.D5Wilson

def ch(u:ℝ):ℂ:=(cosh (u/2):ℝ)
def sh(u:ℝ):ℂ:=(sinh (u/2):ℝ)
def hrot(u:ℝ)(v:V):V:=ch u • v+sh u • C3 v
def hback(u:ℝ)(v:V):V:=ch u • v-sh u • C3 v
lemma ch2_sub_sh2(u:ℝ):ch u^2-sh u^2=1:=by
 unfold ch sh;exact_mod_cast Real.cosh_sq_sub_sinh_sq (u/2)
lemma ch2_add_sh2(u:ℝ):ch u^2+sh u^2=(cosh u:ℂ):=by
 unfold ch sh
 exact_mod_cast (show cosh (u/2)^2+sinh (u/2)^2=cosh u by
  rw [←Real.cosh_two_mul];congr 1;ring)
lemma chsh(u:ℝ):2*ch u*sh u=(sinh u:ℂ):=by
 unfold ch sh
 exact_mod_cast (show 2*cosh (u/2)*sinh (u/2)=sinh u by
  calc
   _=2*sinh (u/2)*cosh (u/2):=by ring
   _=sinh (2*(u/2)):=(Real.sinh_two_mul (u/2)).symm
   _=_:=by rw [show (2:ℝ)*(u/2)=u by ring])

lemma hback_rot(u:ℝ)(v:V):hback u (hrot u v)=v:=by
 unfold hback hrot
 rw [map_add,map_smul,map_smul,C32]
 calc
  _=(ch u^2-sh u^2) • v:=by module
  _=_:=by rw [ch2_sub_sh2,one_smul]
lemma hrot_back(u:ℝ)(v:V):hrot u (hback u v)=v:=by
 unfold hrot hback
 rw [map_sub,map_smul,map_smul,C32]
 calc
  _=(ch u^2-sh u^2) • v:=by module
  _=_:=by rw [ch2_sub_sh2,one_smul]
lemma hback_inj(u:ℝ):Function.Injective (hback u):=by
 intro a b E
 have F:=congrArg (hrot u) E
 simpa only [hrot_back] using F
lemma hback_smul(u:ℝ)(z:ℂ)(v:V):hback u (z • v)=z • hback u v:=by
 unfold hback;rw [map_smul];module

def positiveD3(α:ℝ)(v:V):V:=C3 v-(α:ℂ) • D3 v
def kappaD3(α:ℝ)(v:V):V:= -((electricNorm α:ℂ)⁻¹ • positiveD3 α v)
theorem hyper_conjugation(u α:ℝ)(v:V):
 hback u (positiveD3 α (hrot u v))=
 C3 v-((α:ℂ)*(cosh u:ℂ)) • D3 v+((α:ℂ)*(sinh u:ℂ)) • Q v:=by
 unfold hback positiveD3 hrot
 simp only [map_add,map_sub,map_smul,C32,C3D3,D3C3,C3Q,map_neg]
 calc
  _=(ch u^2-sh u^2) • C3 v-((α:ℂ)*(ch u^2+sh u^2)) • D3 v+
    ((α:ℂ)*(2*ch u*sh u)) • Q v:=by module
  _=_:=by rw [ch2_sub_sh2,ch2_add_sh2,chsh,one_smul]
theorem normalized_D3_equation(u α:ℝ)(hα:|α|<1)(v:V):
 kappaD3 α (hrot u v)= -(hrot u v)↔
 C3 v-((α:ℂ)*(cosh u:ℂ)) • D3 v+((α:ℂ)*(sinh u:ℂ)) • Q v=
 (electricNorm α:ℂ) • v:=by
 have E:(electricNorm α:ℂ)≠0:=by exact_mod_cast (norm_pos hα).ne'
 rw [kappaD3,neg_inj]
 constructor
 · intro h
   have H:=congrArg (fun w:V=>(electricNorm α:ℂ) • w) h
   have H':positiveD3 α (hrot u v)=(electricNorm α:ℂ) • hrot u v:=by
    simpa only [smul_smul,mul_inv_cancel₀ E,one_smul] using H
   have F:=congrArg (hback u) H'
   rwa [hyper_conjugation,hback_smul,hback_rot] at F
 · intro h
   have H':positiveD3 α (hrot u v)=(electricNorm α:ℂ) • hrot u v:=by
    apply hback_inj u
    rwa [hyper_conjugation,hback_smul,hback_rot]
   rw [H',smul_smul,inv_mul_cancel₀ E,one_smul]

/-- Positive eigenweight extraction for an actual involution. -/
lemma positive_Q_scale(v:V)(hv:v≠0){s d:ℝ}(hs:0<s)(hd:0<d)
 (H:(s:ℂ) • Q v=(d:ℂ) • v):s=d∧Q v=v:=by
 have H2:=congrArg Q H
 rw [map_smul,Q2,map_smul] at H2
 have E:((s:ℂ)^2) • v=((d:ℂ)^2) • v:=by
  calc
   _=(s:ℂ) • ((s:ℂ) • v):=by module
   _=(s:ℂ) • ((d:ℂ) • Q v):=by rw [H2]
   _=(d:ℂ) • ((s:ℂ) • Q v):=by module
   _=_:=by rw [H];module
 have F:((s:ℂ)^2-(d:ℂ)^2) • v=0:=by rw [sub_smul,E,sub_self]
 have R:s^2-d^2=0:=by exact_mod_cast (smul_eq_zero.mp F).resolve_right hv
 have L:(s-d)*(s+d)=0:=by nlinarith
 have e:s=d:=sub_eq_zero.mp ((mul_eq_zero.mp L).resolve_right (add_pos hs hd).ne')
 rw [←e] at H
 exact ⟨e,smul_right_injective V (by exact_mod_cast hs.ne':(s:ℂ)≠0) H⟩
lemma C3_nonzero(v:V)(hv:v≠0):C3 v≠0:=by
 intro E;apply hv;rw [←C32 v,E,map_zero]

theorem symmetric_D3_projection(u α:ℝ)(hu:0<u)(hα:0<α)(hα1:α<1)(v:V)
 (hv:v≠0)(hs:admissible v):
 kappaD3 α (hrot u v)= -(hrot u v)↔α*cosh u=1 ∧ Q v=v:=by
 have ha:|α|<1:=by rwa [abs_of_pos hα]
 have hp:0<α*sinh u:=mul_pos hα (sinh_pos_iff.mpr hu)
 rw [normalized_D3_equation u α ha v]
 constructor
 · intro E
   have F:=congrArg S1 E
   simp only [map_add,map_sub,map_smul,S1C3,S1D3,S1Q,hs.1] at F
   have H:(2:ℂ) • (((α:ℂ)*(sinh u:ℂ)) • Q v-(electricNorm α:ℂ) • v)=0:=by
    calc
     _=(C3 v-((α:ℂ)*(cosh u:ℂ)) • D3 v+((α:ℂ)*(sinh u:ℂ)) • Q v)+
       (-C3 v-((α:ℂ)*(cosh u:ℂ)) • (-D3 v)+((α:ℂ)*(sinh u:ℂ)) • Q v)-
       (2:ℂ) • ((electricNorm α:ℂ) • v):=by module
     _=0:=by rw [E,F];module
   have H':((α*sinh u:ℝ):ℂ) • Q v=(electricNorm α:ℂ) • v:=by
    rw [Complex.ofReal_mul]
    exact sub_eq_zero.mp ((smul_eq_zero.mp H).resolve_left (by norm_num))
   obtain ⟨dEq,hQ⟩:=positive_Q_scale v hv hp (norm_pos ha) H'
   have hD:D3 v=C3 v:=by rw [←C3Q,hQ]
   have G:(1-((α:ℂ)*(cosh u:ℂ))) • C3 v=0:=by
    calc
     _=(C3 v-((α:ℂ)*(cosh u:ℂ)) • D3 v+((α:ℂ)*(sinh u:ℂ)) • Q v)-
       (electricNorm α:ℂ) • v:=by rw [hD,hQ,←dEq];push_cast;module
     _=0:=by rw [E,sub_self]
   have Z:α*cosh u=1:=by
    exact_mod_cast eq_of_sub_eq_zero ((smul_eq_zero.mp G).resolve_right (C3_nonzero v hv)) |>.symm
   exact ⟨Z,hQ⟩
 · rintro ⟨Z,hQ⟩
   have hD:D3 v=C3 v:=by rw [←C3Q,hQ]
   have E:1-α^2=(α*sinh u)^2:=by
    have H:=congrArg (fun t:ℝ=>t^2) Z
    have L:=Real.cosh_sq_sub_sinh_sq u
    calc
     _=(α*cosh u)^2-α^2:=by rw [H];ring
     _=_:=by rw [mul_pow,mul_pow];linear_combination α^2*L
   have dEq:electricNorm α=α*sinh u:=by rw [electricNorm,E,Real.sqrt_sq hp.le]
   rw [hD,hQ,dEq]
   have ZC:(α:ℂ)*(cosh u:ℂ)=1:=by exact_mod_cast Z
   rw [ZC,one_smul,sub_self,zero_add]
   push_cast <;> rfl

#print axioms hyper_conjugation
#print axioms positive_Q_scale
#print axioms symmetric_D3_projection
end AdS5CFT4.SUSY.D5Wilson
