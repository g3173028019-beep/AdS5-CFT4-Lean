import AdS5CFT4.Perturbative.QSCSmallSpinTailInverse

/-! All five actual twist-two first-small-spin mu corrections
on the upper physical sheet. The common representative uses one
harmonically subtracted inverse and genuinely absolutely summable
Bessel tails. The linearized unit Pfaffian holds pointwise. Global
zero-mode selection and the P correction are separate conditions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex
open AdS5CFT4.Perturbative.QSC (Mu matrix pf)
set_option backward.isDefEq.respectTransparency false

def yy(u:ℂ):ℂ:= -I*u
def primU(g:ℝ)(u:ℂ):ℂ:=I*yy u*(yy u-1)/(2*(g:ℂ))

theorem yy_shift(u:ℂ):yy (u+I)=yy u+1:=by
  unfold yy;rw [mul_add,show (-I)*I=1 by rw [neg_mul,I_mul_I,neg_neg]]

theorem primU_shift(g:ℝ)(G:0<g)(u:ℂ):primU g (u+I)-primU g u=u/(g:ℂ):=by
  unfold primU
  rw [yy_shift]
  unfold yy
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']
  ring_nf <;>simp [I_sq] <;>ring

def mu12(g:ℝ)(ε u:ℂ):ℂ:=
  let c:=2*Real.pi*g
  ε^2*((besselA c+besselB c)*harmonicInverse g u+tailInverse g (Arem c) u-
    speriod u*tailInverse g (fun _=>1) u)

def mu14(g:ℝ)(ε u:ℂ):ℂ:=
  let c:=2*Real.pi*g
  (-mu12 g ε u)+ε^2*(tailInverse g (Brem c) u+besselA c*primU g u-speriod u*yy u)

def mu24(g:ℝ)(ε u:ℂ):ℂ:=
  let c:=2*Real.pi*g
  ε^2*((besselA c)^2*yy u+tailInverse g (Crem c) u+
    speriod u*((besselB c-besselA c)*harmonicInverse g u+tailInverse g (Drem c) u))

def mu34(g:ℝ)(ε u:ℂ):ℂ:=2*mu14 g ε u+speriod u*firstMu13 g ε u

def firstMu(g:ℝ)(ε u:ℂ):Mu:=
  ⟨mu12 g ε u,firstMu13 g ε u,mu14 g ε u,mu24 g ε u,mu34 g ε u⟩

theorem physical_rapidity_sum(g:ℝ)(G:0<g)(u:ℂ)(U:0<u.im):
    exterior g u+invX g u=u/(g:ℂ):=by
  have E:uniformU g (exterior g u)=u:=(exterior_spec g u G U).2
  unfold uniformU at E
  unfold invX
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr G.ne')).2 (by rwa [mul_comm])

theorem physical_period(g:ℝ)(G:0<g)(u:ℂ)(U:0<u.im):
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+invX g u))=speriod u:=by
  rw [physical_rapidity_sum g G u U]
  unfold speriod
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']

theorem mu12_shift(g:ℝ)(G:0<g)(ε u:ℂ)(U:1≤u.im):
    mu12 g ε (u+I)-mu12 g ε u=disc (2*Real.pi*g) ε (exterior g u) 0 1:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=norm_pos_iff.mp (by linarith [(exterior_spec g u G (by linarith)).1])
  have H:mu12 g ε (u+I)-mu12 g ε u=ε^2*((besselA c+besselB c)*(harmonicInverse g (u+I)-harmonicInverse g u)+
    (tailInverse g (Arem c) (u+I)-tailInverse g (Arem c) u)-
    speriod u*(tailInverse g (fun _=>1) (u+I)-tailInverse g (fun _=>1) u)):=by
      unfold mu12
      dsimp only [c]
      rw [speriod_shift]
      ring
  rw [H,harmonic_inverse_shift g G u U,tail_inverse_shift g G _ (Arem_cont c C) u U,
    tail_inverse_shift g G _ continuous_const u U]
  have R:=(all_source_rows c ε (exterior g u) C Z).1
  change _=disc c ε (exterior g u) 0 1
  rw [R]
  change _=ε^2*((besselA c+besselB c)*invX g u+(invX g u)^2*Arem c (invX g u)-
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+invX g u))*(invX g u)^2)
  rw [physical_period g G u (by linarith)]
  ring

theorem mu14_shift(g:ℝ)(G:0<g)(ε u:ℂ)(U:1≤u.im):
    mu14 g ε (u+I)-mu14 g ε u=disc (2*Real.pi*g) ε (exterior g u) 0 3:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=norm_pos_iff.mp (by linarith [(exterior_spec g u G (by linarith)).1])
  have H:mu14 g ε (u+I)-mu14 g ε u= -(mu12 g ε (u+I)-mu12 g ε u)+
    ε^2*((tailInverse g (Brem c) (u+I)-tailInverse g (Brem c) u)+
      besselA c*(primU g (u+I)-primU g u)-speriod u*(yy (u+I)-yy u)):=by
      unfold mu14
      dsimp only [c]
      rw [speriod_shift]
      ring
  rw [H,mu12_shift g G ε u U,tail_inverse_shift g G _ (Brem_cont c C) u U,
    primU_shift g G,yy_shift]
  have R:=(all_source_rows c ε (exterior g u) C Z).2.2.1
  change _=disc c ε (exterior g u) 0 3
  rw [R]
  change _= -disc c ε (exterior g u) 0 1+ε^2*((invX g u)^2*Brem c (invX g u)+
    besselA c*(exterior g u+invX g u)-Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+invX g u)))
  rw [physical_period g G u (by linarith),physical_rapidity_sum g G u (by linarith)]
  ring

theorem mu24_shift(g:ℝ)(G:0<g)(ε u:ℂ)(U:1≤u.im):
    mu24 g ε (u+I)-mu24 g ε u=disc (2*Real.pi*g) ε (exterior g u) 1 3:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=norm_pos_iff.mp (by linarith [(exterior_spec g u G (by linarith)).1])
  have H:mu24 g ε (u+I)-mu24 g ε u=ε^2*((besselA c)^2*(yy (u+I)-yy u)+
    (tailInverse g (Crem c) (u+I)-tailInverse g (Crem c) u)+
    speriod u*((besselB c-besselA c)*(harmonicInverse g (u+I)-harmonicInverse g u)+
      (tailInverse g (Drem c) (u+I)-tailInverse g (Drem c) u))):=by
      unfold mu24
      dsimp only [c]
      rw [speriod_shift]
      ring
  rw [H,yy_shift,harmonic_inverse_shift g G u U,
    tail_inverse_shift g G _ (Crem_cont c C) u U,tail_inverse_shift g G _ (Drem_cont c C) u U]
  have R:=(all_source_rows c ε (exterior g u) C Z).2.2.2.2.1
  change _=disc c ε (exterior g u) 1 3
  rw [R]
  change _=ε^2*((besselA c)^2+(invX g u)^2*Crem c (invX g u)+
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+invX g u))*
      ((besselB c-besselA c)*invX g u+(invX g u)^2*Drem c (invX g u)))
  rw [physical_period g G u (by linarith)]
  ring

theorem mu13_shift_actual(g:ℝ)(G:0<g)(ε u:ℂ)(U:1≤u.im):
    firstMu13 g ε (u+I)-firstMu13 g ε u=disc (2*Real.pi*g) ε (exterior g u) 0 2:=by
  rw [actual_mu13_shift g ε u G U]
  rfl

theorem mu34_shift(g:ℝ)(G:0<g)(ε u:ℂ)(U:1≤u.im):
    mu34 g ε (u+I)-mu34 g ε u=disc (2*Real.pi*g) ε (exterior g u) 2 3:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=norm_pos_iff.mp (by linarith [(exterior_spec g u G (by linarith)).1])
  unfold mu34
  rw [speriod_shift]
  have R:=(all_source_rows c ε (exterior g u) C Z).2.2.2.2.2
  change _=disc c ε (exterior g u) 2 3
  rw [R]
  change _=2*disc c ε (exterior g u) 0 3+
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+invX g u))*disc c ε (exterior g u) 0 2
  rw [physical_period g G u (by linarith),←mu14_shift g G ε u U,←mu13_shift_actual g G ε u U]
  ring

def perturbedMu(g:ℝ)(ε u t:ℂ):Mu:=
  let m:=spinMu u
  let v:=firstMu g ε u
  ⟨m.a+t*v.a,m.b+t*v.b,m.c+t*v.c,m.d+t*v.d,m.e+t*v.e⟩

theorem coordinate_matrix_shift(a b:Mu)(f:Fin 4→Fin 4→ℂ)
    (A:a.a-b.a=f 0 1)(B:a.b-b.b=f 0 2)(C:a.c-b.c=f 0 3)
    (D:a.d-b.d=f 1 3)(E:a.e-b.e=f 2 3)(F:f 1 2=f 0 3)
    (K:∀i j,f j i= -f i j)(H:∀i,f i i=0):
    ∀i j:Fin 4,matrix a i j-matrix b i j=f i j:=by
  intro i j
  fin_cases i <;>fin_cases j <;>
    simp [matrix,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
    first | exact A | exact B | exact C | exact D | exact E | exact C.trans F.symm |
      (rw [K];linear_combination -A) | (rw [K];linear_combination -B) |
      (rw [K];linear_combination -C) | (rw [K,F];linear_combination -C) |
      (rw [K];linear_combination -D) | (rw [K];linear_combination -E) |
      (rw [H] <;> ring)

theorem full_actual_linear_shift(g:ℝ)(G:0<g)(ε u:ℂ)(U:1≤u.im):
    ∀i j:Fin 4,matrix (firstMu g ε (u+I)) i j-matrix (firstMu g ε u) i j=
      disc (2*Real.pi*g) ε (exterior g u) i j:=by
  have Z:exterior g u≠0:=norm_pos_iff.mp (by linarith [(exterior_spec g u G (by linarith)).1])
  apply coordinate_matrix_shift
  · exact mu12_shift g G ε u U
  · exact mu13_shift_actual g G ε u U
  · exact mu14_shift g G ε u U
  · exact mu24_shift g G ε u U
  · exact mu34_shift g G ε u U
  · exact (all_source_rows _ ε _ (by positivity) Z).2.2.2.1
  · intro i j;unfold disc;ring
  · intro i;unfold disc;ring

theorem actual_linearized_pf(g:ℝ)(ε u t:ℂ):
    pf (perturbedMu g ε u t)=1+t^2*pf (firstMu g ε u):=by
  unfold perturbedMu spinMu firstMu pf mu34 speriod
  dsimp only
  ring

#print axioms full_actual_linear_shift
#print axioms actual_linearized_pf
end AdS5CFT4.Perturbative.QSC.SmallSpin
