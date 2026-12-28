import AdS5CFT4.Perturbative.NearBMNTreeForward

/-! Actual same-polarization highest-charge SU(2) sphere
two-impurity vertex at opposite finite-volume momenta.
Reuse the previously derived literal quartic action coefficient,
not a scattering amplitude as a Hamiltonian matrix element. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Complex NearBMN

def circPolar (plus:Bool):Fin 2→ℂ:=fun i=>
  if i=0 then 1/(Real.sqrt 2:ℂ) else (if plus then I else -I)/(Real.sqrt 2:ℂ)

def fourPolar(i:Fin 4):Fin 2→ℂ:=circPolar (decide (i.val<2))
-- Bool constructor through decide, literal two incoming and two outgoing polarizations

theorem circPolar_conj(i:Fin 2):circPolar false i=star (circPolar true i):=by
  fin_cases i <;>simp [circPolar,Complex.star_def,Complex.conj_I]

theorem polar_sq:((Real.sqrt 2:ℝ):ℂ)^2=2:=by
  exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))

theorem polar_ne:(Real.sqrt 2:ℂ)≠0:=by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'

theorem polar_bilinear (a b:Bool):
    (∑ i:Fin 2,circPolar a i*circPolar b i)=if a=b then 0 else 1:=by
  cases a <;>cases b <;>simp [circPolar,Fin.sum_univ_two]
  all_goals field_simp [polar_ne] <;>ring_nf <;>simp [I_sq,polar_sq] <;>norm_num

def polarGram:BForm:=gram fourPolar
theorem actual_gram(i j:Fin 4):
    polarGram i j=if (i.val<2)↔(j.val<2) then 0 else 1:=by
  unfold polarGram gram fourPolar
  rw [polar_bilinear]
  by_cases A:i.val<2 <;>by_cases B:j.val<2 <;>simp [A,B]

def boxOmega(p:ℝ):ℝ:=Real.sqrt (1+p^2)

theorem boxOmega_pos(p:ℝ):0<boxOmega p:=by unfold boxOmega;positivity
theorem boxOmega_sq(p:ℝ):boxOmega p^2=1+p^2:=Real.sq_sqrt (by positivity)

theorem opposite_sphere_vertex(a p:ℝ):
    readout (sourceAction (a:ℂ) polarGram 0 (legs (boxOmega p) (boxOmega p)) (legs p (-p)))=
      (8*(1-2*a)*(boxOmega p)^2*p^2:ℝ):=by
  have E:(boxOmega p:ℂ)^2=(p:ℂ)^2+1:=by exact_mod_cast (boxOmega_sq p).trans (by ring)
  have F:(boxOmega p:ℂ)^2=(-p:ℂ)^2+1:=by rw [neg_sq];exact E
  have Sym:∀i j,polarGram i j=polarGram j i:=gram_symm fourPolar
  rw [sphere_forward _ _ _ _ _ polarGram Sym E F]
  simp [actual_gram,flux]
  push_cast
  ring

#print axioms polar_bilinear
#print axioms opposite_sphere_vertex
end AdS5CFT4.Perturbative.NearBMN.FiniteBox
