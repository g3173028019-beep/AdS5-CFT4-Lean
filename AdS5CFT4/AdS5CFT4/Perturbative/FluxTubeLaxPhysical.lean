import AdS5CFT4.Perturbative.FluxTubeLaxEigenfunction

/-! Source SVW 1208.0841 (47),(50),(53),(59): independent check
of the actual scalar field-contraction normalization and boundary
projection of the ordered differential Lax operator used above.
All normalization factors are explicit. This does not assert
commutation with the full light-ray integral Hamiltonian. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Lax
open Complex Matrix
open scoped Matrix

def left10(f:FieldFn)(x y:ℂ):ℂ:=I*deriv (fun t=>f t y) x
def left11(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=wSpec*f x y-I*J0x s f x y
def Jplusy(s:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=y^2*deriv (fun t=>f x t) y+2*s*y*f x y
def right01(s:ℂ)(f:FieldFn)(x y:ℂ):ℂ:= -I*Jplusy s f x y
def right11(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=wSpec*f x y-I*J0y s f x y

def Lentry(s wSpec:ℂ):Matrix (Fin 2) (Fin 2) (FieldFn→FieldFn):=
    !![left00 s wSpec,left01 s;left10,left11 s wSpec]
def Rentry(s wSpec:ℂ):Matrix (Fin 2) (Fin 2) (FieldFn→FieldFn):=
    !![right00 s wSpec,right01 s;right10,right11 s wSpec]
def orderedNumerator(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
    fun i j=>∑ k:Fin 2,Lentry s wSpec i k (Rentry s wSpec k j f) x y

theorem actual_monodromy_binding(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):
    dotProduct (sZero ᵥ*epsilon) (orderedNumerator s wSpec f x y *ᵥ sInfinity)/
      dotProduct (sZero ᵥ*epsilon) sInfinity=transfer s wSpec f x y:=by
  rw [actual_boundary_projection]
  simp [orderedNumerator,Lentry,Rentry,transfer,Fin.sum_univ_two]

def freeProp(x y:ℂ):ℂ:=(x-y)⁻¹
theorem actual_free_dx {x y:ℂ}(D:x≠y):
    deriv (fun t=>freeProp t y) x= -((x-y)^2)⁻¹:=by
  have H:=((hasDerivAt_id x).sub_const y).inv (sub_ne_zero.mpr D)
  change deriv (fun t=>(t-y)⁻¹) x= -((x-y)^2)⁻¹
  have Hd : HasDerivAt (fun t:ℂ=>(t-y)⁻¹) (-1/(x-y)^2) x := H
  convert Hd.deriv using 1 <;> ring

def reducedUnnormalized(wSpec:ℂ)(x y:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
    fun i j=>Lentry (1/2) wSpec i j freeProp x y/freeProp x y

theorem actual_reduced_R(wSpec:ℂ){x y:ℂ}(D:x≠y):
    reducedUnnormalized wSpec x y=
      !![wSpec-I/2*(x+y)/(x-y),I*x*y/(x-y);-I/(x-y),wSpec+I/2*(x+y)/(x-y)]:=by
  have H:=sub_ne_zero.mpr D
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [reducedUnnormalized,Lentry,left00,left01,left10,left11,J0x,Jplusx,actual_free_dx D] <;> unfold freeProp <;>
    field_simp [H] <;>ring

#print axioms actual_monodromy_binding
#print axioms actual_reduced_R
end AdS5CFT4.Perturbative.FluxTube.Lax
