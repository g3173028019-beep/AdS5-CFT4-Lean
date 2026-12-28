import AdS5CFT4.Moduli.STUScalarEquations
/-! Literal canonical trace-reversed 5d STU stress tensor and Maxwell
equations. Derive normalized coefficients by summing the actual raised
two-form in all five coordinates. The purely radial electric forms
make the Chern–Simons F∧F term vanish (checked below). -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Ix
open scoped BigOperators
def fieldSq(U V W E:ℝ):ℝ:=sum5 (fun i=>sum5 (fun j=>electricF E i j*raised U V W E i j))
def fieldBilin(U V W E:ℝ)(i j:Ix):ℝ:=sum5 (fun a=>sum5 (fun b=>
  electricF E i a*inverse U V W a b*electricF E j b))
theorem actual_fieldSq(U V W E:ℝ):
    fieldSq U V W E= -2*exp (-2*(U+V))*E^2:=by
  unfold fieldSq
  simp_rw [actual_raised]
  simp [sum5,electricF]
  ring
def EM(U V W X E:ℝ)(i j:Ix):ℝ:=exp (-2*X)/2*
  (fieldBilin U V W E i j-metric U V W i j*fieldSq U V W E/6)
def electricCoeff : Ix→ℝ
  | t | r=> -(1/3)
  | x _=>1/6
theorem true_EM(U V W X E:ℝ)(i j:Ix):
    EM U V W X E i j=exp (-2*V)*metric U V W i j*
      (exp (-2*X-2*U)*E^2*electricCoeff i):=by
  have u:exp (-2*U)=(exp (2*U))⁻¹:=by rw [show -2*U=-(2*U) by ring,exp_neg]
  have v:exp (-2*V)=(exp (2*V))⁻¹:=by rw [show -2*V=-(2*V) by ring,exp_neg]
  have uv:exp (-2*(U+V))=exp (-2*U)*exp (-2*V):=by rw [←exp_add];congr 1;ring
  have xu:exp (-2*X-2*U)=exp (-2*X)*exp (-2*U):=by rw [←exp_add];congr 1;ring
  rw [EM,actual_fieldSq,uv,xu,u,v]
  cases i <;>cases j <;>simp [fieldBilin,sum5,electricF,inverse,metric,electricCoeff,ite_mul,mul_ite,u,v]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [(exp_pos (2*U)).ne',(exp_pos (2*V)).ne'] <;>ring
def dScalar (d:ℝ):Ix→ℝ | r=>d | _=>0
def species(Q:Charge)(M L r:ℝ)(a:Fin 3)(i j:Ix):ℝ:=
  EM (U Q M L r) (V Q M L r) (W Q L r) (lX Q a r) (ED Q M L r a) i j+
  (dScalar (XD Q a r) i*dScalar (XD Q a r) j)/2-
  4/(3*L^2)*exp (-lX Q a r)*metric (U Q M L r) (V Q M L r) (W Q L r) i j
def actualMatter(Q:Charge)(M L r:ℝ)(i j:Ix):ℝ:=
  species Q M L r 0 i j+species Q M L r 1 i j+species Q M L r 2 i j
theorem species_normalized {Q:Charge}{L:ℝ}(lp:0<L)(M r:ℝ)(a:Fin 3)(i j:Ix):
    species Q M L r a i j=exp (-2*V Q M L r)*
      metric (U Q M L r) (V Q M L r) (W Q L r) i j*
      (eScaled Q M L r a*electricCoeff i+(if i=Ix.r then XD Q a r^2/2 else 0)-4/3*pScaled Q M L r a):=by
  let v:=V Q M L r
  let g:=metric (U Q M L r) v (W Q L r) i j
  have e:exp (-2*v)*exp (2*v)=1:=exp_cancel _
  have h:exp (-2*v)*exp (-lX Q a r+2*v)=exp (-lX Q a r):=by
    rw [←exp_add];congr 1;ring
  have p:exp (-2*v)*g*(4/3*pScaled Q M L r a)=4/(3*L^2)*exp (-lX Q a r)*g:=by
    unfold pScaled
    change exp (-2*v)*g*(4/3*(exp (-lX Q a r+2*v)/L^2))=_
    rw [show exp (-2*v)*g*(4/3*(exp (-lX Q a r+2*v)/L^2))=
      4/(3*L^2)*g*(exp (-2*v)*exp (-lX Q a r+2*v)) by ring,h]
    ring
  have kin:(dScalar (XD Q a r) i*dScalar (XD Q a r) j)/2=
      exp (-2*v)*g*(if i=Ix.r then XD Q a r^2/2 else 0):=by
    unfold g
    cases i <;>cases j <;>simp [metric,dScalar]
    rw [show -(2*v)= -2*v by ring,e]
    ring
  unfold species
  rw [true_EM,kin,←p]
  change exp (-2*v)*g*(eScaled Q M L r a*electricCoeff i)+
    exp (-2*v)*g*(if i=Ix.r then XD Q a r^2/2 else 0)-
    exp (-2*v)*g*(4/3*pScaled Q M L r a)=_
  ring
theorem true_matter {Q:Charge}{L:ℝ}(lp:0<L)(M r:ℝ)(i j:Ix):
    actualMatter Q M L r i j=exp (-2*V Q M L r)*
      metric (U Q M L r) (V Q M L r) (W Q L r) i j*sourceCoeff Q M L r i:=by
  unfold actualMatter
  simp_rw [species_normalized lp]
  cases i <;>simp [sourceCoeff,sourceE,sourceP,sourceK,electricCoeff] <;>ring
theorem full_Einstein {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(mp:0≤M)(i j:Ix):
    ricci (U Q M L) (V Q M L) (W Q L) r i j=actualMatter Q M L r i j:=by
  rw [true_matter lp M r, true_Einstein lp rp qp dp mp]
def MaxwellCurrent(Q:Charge)(M L:ℝ)(a:Fin 3)(i j:Ix)(r:ℝ):ℝ:=
  volume (U Q M L r) (V Q M L r) (W Q L r)*exp (-2*lX Q a r)*
  raised (U Q M L r) (V Q M L r) (W Q L r) (ED Q M L r a) i j
def MaxwellDiv(Q:Charge)(M L:ℝ)(a:Fin 3)(j:Ix)(r:ℝ):ℝ:=
  sum5 (fun i=>coordD i (MaxwellCurrent Q M L a i j) r)
theorem true_Maxwell {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(a:Fin 3)(j:Ix):
    MaxwellDiv Q M L a j r=0:=by
  unfold MaxwellDiv sum5 coordD
  cases j
  · simp only [reduceCtorEq,if_false,if_true,zero_add,Finset.sum_const_zero,add_zero]
    exact Maxwell_flux_constant lp rp qp a
  · have eq:MaxwellCurrent Q M L a Ix.r Ix.r=fun _=>0:=by funext t;unfold MaxwellCurrent;rw [actual_raised];simp [electricF]
    simp [eq]
  · rename_i i
    have eq:MaxwellCurrent Q M L a Ix.r (x i) = fun _=>0:=by funext t;unfold MaxwellCurrent;rw [actual_raised];simp [electricF]
    simp [eq]
-- A fully antisymmetrized pair of purely electric fields is zero:
-- each nonzero two-form uses the same t/r pair.
def fourWedge(E F:ℝ)(i j k l:Ix):ℝ:=
  electricF E i j*electricF F k l-electricF E i k*electricF F j l+
  electricF E i l*electricF F j k+electricF E k l*electricF F i j-
  electricF E j l*electricF F i k+electricF E j k*electricF F i l
theorem purely_electric_CS(E F:ℝ)(i j k l:Ix):fourWedge E F i j k l=0:=by
  cases i <;>cases j <;>cases k <;>cases l <;>simp [fourWedge,electricF] <;>ring
#print axioms true_EM
#print axioms full_Einstein
#print axioms true_Maxwell
#print axioms purely_electric_CS
end AdS5CFT4.Moduli.STU
