import AdS5CFT4.Perturbative.DefectKonishiTadpoleFunnel

/-! Actual orthonormal six-position two-impurity sector of a four-site
periodic SU(2) chain. The cyclic highest-weight subspace has dimension
one: four adjacent amplitudes a and two alternating amplitudes −2a.
Thus any cyclic highest-weight loop-corrected real Bethe vector has
the same normalized shape, with positive phase fixed. The preservation
of cyclicity and global SU(2) at two loops is physical input. The
finite position action, singlet, free spin Gram, MPS and AMPS are
independent literal computations, not a conjectured Bethe norm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Matrix Finset

def pair : Fin 6→Fin 4×Fin 4 := ![(0,1),(1,2),(2,3),(0,3),(0,2),(1,3)]
def rotate : Fin 6→Fin 6 := ![1,2,3,0,5,4]
def pairWord(j:Fin 6)(i:Fin 4):Bool :=
  if i=(pair j).1 ∨ i=(pair j).2 then false else true

theorem actual_rotation(j:Fin 6)(i:Fin 4):
    pairWord (rotate j) (i+1)=pairWord j i:=by
  fin_cases j <;> fin_cases i <;> decide

def cyclic(v:Fin 6→ℝ):Prop:=∀j,v (rotate j)=v j
def raising(v:Fin 6→ℝ)(i:Fin 4):ℝ:=
  ∑ j, if i=(pair j).1 ∨ i=(pair j).2 then v j else 0

def orbitState(a b:ℝ):Fin 6→ℝ:=![a,a,a,a,b,b]
def singlet(a:ℝ):Fin 6→ℝ:=orbitState a (-2*a)

theorem actual_cyclic_shape(v:Fin 6→ℝ)(C:cyclic v):
    v=orbitState (v 0) (v 4):=by
  have E0:=C 0
  have E1:=C 1
  have E2:=C 2
  have E4:=C 4
  norm_num [rotate] at E0 E1 E2 E4
  funext j
  fin_cases j <;> simp [orbitState,E0,E1,E2,E4]

theorem orbit_raising(a b:ℝ)(i:Fin 4):raising (orbitState a b) i=2*a+b:=by
  fin_cases i <;> norm_num [raising,pair,orbitState,Fin.sum_univ_succ] <;> ring

theorem singlet_characterization(v:Fin 6→ℝ)(C:cyclic v)(Q:∀i,raising v i=0):
    v=singlet (v 0):=by
  have V:=actual_cyclic_shape v C
  have E:=Q 0
  rw [V,orbit_raising] at E
  have B:v 4= -2*v 0:=by linarith
  unfold singlet
  rw [←B]
  exact V

theorem actual_singlet(a:ℝ):cyclic (singlet a) ∧ ∀i,raising (singlet a) i=0:=by
  constructor
  · intro j;fin_cases j <;> norm_num [cyclic,singlet,orbitState,rotate]
  · intro i;rw [singlet,orbit_raising];ring

def gram(v:Fin 6→ℝ):ℝ:=∑ j,(v j)^2
theorem singlet_gram(a:ℝ):gram (singlet a)=12*a^2:=by
  norm_num [gram,singlet,orbitState,Fin.sum_univ_succ]
  ring

variable {ι:Type*}[Fintype ι][DecidableEq ι]
def pairRead(A B:Matrix ι ι ℂ)(j:Fin 6):ℂ:=
  tr4 (field A B (pairWord j 0)) (field A B (pairWord j 1))
    (field A B (pairWord j 2)) (field A B (pairWord j 3))

def mpsPacket(A B:Matrix ι ι ℂ)(v:Fin 6→ℝ):ℂ:=∑j,(v j:ℂ)*pairRead A B j
def ampsPacket(A B:Matrix ι ι ℂ)(v:Fin 6→ℝ):ℂ:=∑j,(v j:ℂ)*amputated A B (pairWord j)

theorem orbit_mps(A B:Matrix ι ι ℂ)(a b:ℝ):
    mpsPacket A B (orbitState a b)=4*(a:ℂ)*tr4 A A B B+2*(b:ℂ)*tr4 A B A B:=by
  obtain ⟨E,F,G,H⟩:=trace_rotation_table A B
  norm_num [mpsPacket,pairRead,orbitState,pairWord,pair,field,Fin.sum_univ_succ,E,F,G,H]
  ring

theorem orbit_amps(A B:Matrix ι ι ℂ)(a b:ℝ):
    ampsPacket A B (orbitState a b)=4*(a:ℂ)*((A*A).trace+(B*B).trace):=by
  norm_num [ampsPacket,amputated,amputate,orbitState,pairWord,pair,field,Fin.sum_univ_succ]
  ring

theorem singlet_mps(A B:Matrix ι ι ℂ)(a:ℝ):
    mpsPacket A B (singlet a)=4*(a:ℂ)*K A B:=by
  rw [singlet,orbit_mps]
  unfold K
  push_cast
  ring

theorem singlet_amps(A B:Matrix ι ι ℂ)(a:ℝ):
    ampsPacket A B (singlet a)=4*(a:ℂ)*((A*A).trace+(B*B).trace):=
  orbit_amps _ _ _ _

#print axioms actual_rotation
#print axioms singlet_characterization
#print axioms singlet_gram
#print axioms singlet_mps
#print axioms singlet_amps
end AdS5CFT4.Perturbative.DefectKonishi
