import AdS5CFT4.Moduli.EqualRHopfBase
import AdS5CFT4.Moduli.EqualRRNFrame
/-! Electric canonical F/√3 plus the independent true 2J/L
horizontal contact curvature in the 9d product base. All correction
tensor entries and the divergence are explicitly contracted using
the actual Lorentzian time sign. The retained product normal jet
keeps both independent base curvatures. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open Real Finset
open scoped BigOperators

abbrev Base:=Fin 5 ⊕ Fin 4
abbrev Ten:=CircleKK.Lift Base
def baseEta:Base→ℝ:=Sum.elim extSign cpEta
def Kcurv(L E:ℝ):Base→Base→ℝ
  | .inl a,.inl b=>extElectric (E/sqrt 3) a b
  | .inr a,.inr b=>cpF L a b
  | _,_=>0
theorem Kcurv_anti(L E:ℝ)(a b:Base):Kcurv L E a b= -Kcurv L E b a:=by
  cases a with
  | inl a =>
    cases b with
    | inl b => fin_cases a <;> fin_cases b <;> simp [Kcurv,extElectric]
    | inr b => simp [Kcurv]
  | inr a =>
    cases b with
    | inl b => simp [Kcurv]
    | inr b => exact cpF_antisym L a b

def productDΓ(DB:Fin 5→Fin 5→Fin 5→Fin 5→ℝ)(DC:Fin 4→Fin 4→Fin 4→Fin 4→ℝ):
    Base→Base→Base→Base→ℝ
  | .inl a,.inl b,.inl c,.inl d=>DB a b c d
  | .inr a,.inr b,.inr c,.inr d=>DC a b c d
  | _,_,_,_=>0
def productDF(DF:Fin 5→Fin 5→Fin 5→ℝ):Base→Base→Base→ℝ
  | .inl a,.inl b,.inl c=>DF a b c/sqrt 3
  | _,_,_=>0
theorem productDF_anti (DF:Fin 5→Fin 5→Fin 5→ℝ)(Danti:∀a b c,DF a b c= -DF a c b)
    (i j k:Base):productDF DF i j k= -productDF DF i k j:=by
  cases i <;>cases j <;>cases k <;>simp [productDF]
  rw [Danti _ _ _,neg_div]

theorem baseRicci_product_left(DB:Fin 5→Fin 5→Fin 5→Fin 5→ℝ)(DC:Fin 4→Fin 4→Fin 4→Fin 4→ℝ)(a b:Fin 5):
    CircleKK.baseRicci (productDΓ DB DC) (.inl a) (.inl b)=CircleKK.baseRicci DB a b:=by
  simp [CircleKK.baseRicci,productDΓ,Fintype.sum_sum_type]
theorem baseRicci_product_right(DB:Fin 5→Fin 5→Fin 5→Fin 5→ℝ)(DC:Fin 4→Fin 4→Fin 4→Fin 4→ℝ)(a b:Fin 4):
    CircleKK.baseRicci (productDΓ DB DC) (.inr a) (.inr b)=CircleKK.baseRicci DC a b:=by
  simp [CircleKK.baseRicci,productDΓ,Fintype.sum_sum_type]
theorem baseRicci_product_mixed(DB:Fin 5→Fin 5→Fin 5→Fin 5→ℝ)(DC:Fin 4→Fin 4→Fin 4→Fin 4→ℝ)(a:Fin 5)(b:Fin 4):
    CircleKK.baseRicci (productDΓ DB DC) (.inl a) (.inr b)=0 ∧
    CircleKK.baseRicci (productDΓ DB DC) (.inr b) (.inl a)=0:=by
  simp [CircleKK.baseRicci,productDΓ,Fintype.sum_sum_type]

def extContract(E:ℝ)(i:Fin 5):ℝ:=if i=0 then E^2/3 else if i=1 then -E^2/3 else 0
theorem Kcontract_left(L E:ℝ)(a b:Fin 5):
    (∑i:Base,baseEta i*Kcurv L E (.inl a) i*Kcurv L E (.inl b) i)=
      if a=b then extContract E a else 0:=by
  rw [Fintype.sum_sum_type]
  simp only [baseEta,Kcurv,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,sum_const_zero,add_zero]
  fin_cases a <;>fin_cases b <;>norm_num [extSign,extElectric,extContract,Fin.sum_univ_succ] <;>
    rw [←sq,div_pow,sq_sqrt (by norm_num:(0:ℝ)≤3)] <;>ring

theorem Kcontract_right(L E:ℝ)(a b:Fin 4):
    (∑i:Base,baseEta i*Kcurv L E (.inr a) i*Kcurv L E (.inr b) i)=
      if a=b then 4/L^2 else 0:=by
  rw [Fintype.sum_sum_type]
  simp only [baseEta,Kcurv,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,sum_const_zero,zero_add]
  exact cpF_contraction L a b
theorem Kcontract_mixed(L E:ℝ)(a:Fin 5)(b:Fin 4):
    (∑i:Base,baseEta i*Kcurv L E (.inl a) i*Kcurv L E (.inr b) i)=0 ∧
    (∑i:Base,baseEta i*Kcurv L E (.inr b) i*Kcurv L E (.inl a) i)=0:=by
  simp [Fintype.sum_sum_type,baseEta,Kcurv]
theorem Kcurv_square(L E:ℝ):
    (∑i:Base,∑j:Base,baseEta i*baseEta j*(Kcurv L E i j)^2)=16/L^2-2*E^2/3:=by
  simp_rw [Fintype.sum_sum_type]
  simp [baseEta,Kcurv,cpEta,cpF,j4,extSign,extElectric,Fin.sum_univ_succ]
  rw [div_pow,sq_sqrt (by norm_num:(0:ℝ)≤3)]
  ring

theorem Kdivergence_zero(DF:Fin 5→Fin 5→Fin 5→ℝ)(maxwell:∀a,∑i:Fin 5,extSign i*DF i a i=0)(a:Base):
    (∑i:Base,baseEta i*productDF DF i a i)=0:=by
  cases a with
  | inl a=>
    simp only [Fintype.sum_sum_type,baseEta,productDF,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero]
    change (∑i:Fin 5, extSign i*(DF i a i/sqrt 3))=0
    simp_rw [←mul_div_assoc]
    rw [←sum_div,maxwell,zero_div]
  | inr a=>simp [Fintype.sum_sum_type,baseEta,productDF]

def tenRicci(L E:ℝ)(DB:Fin 5→Fin 5→Fin 5→Fin 5→ℝ)(DC:Fin 4→Fin 4→Fin 4→Fin 4→ℝ)
    (DF:Fin 5→Fin 5→Fin 5→ℝ):Ten→Ten→ℝ:=
  CircleKK.ricci baseEta (Kcurv L E) (productDΓ DB DC) (productDF DF)

#print axioms Kcurv_anti
#print axioms Kcontract_left
#print axioms Kcontract_right
#print axioms Kcurv_square
#print axioms Kdivergence_zero
end AdS5CFT4.Moduli.EqualR
