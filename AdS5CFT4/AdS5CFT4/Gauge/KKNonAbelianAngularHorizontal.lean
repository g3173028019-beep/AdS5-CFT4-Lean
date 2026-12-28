import AdS5CFT4.Gauge.KKNonAbelianAngularForms
/-! The actual gauged angular volume vanishes on every list with
a horizontal lift, not only on constant frames. This makes its
ordinary derivative-of-evaluation terms identically zero in
HHVVVV, since omitting any one argument retains a horizontal
slot. The same fact holds for the gauged angular three-form.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian

def angularVolume(B:Conn)(y:Vec)(x:Fin 5→Base)(u:Fin 5→Vec):ℝ:=
    det6 (Fin.cases y (fun i=>verticalPart B (x i) y (u i)))

theorem actual_angularVolume_horizontal(B:Conn)(y:Vec)(x:Fin 5→Base)(u:Fin 5→Vec)(i:Fin 5)
    (hi:u i=horizontal B (x i) y):angularVolume B y x u=0:=by
  unfold angularVolume
  apply det6_zero_row _ i.succ
  change verticalPart B (x i) y (u i)=0
  rw [hi,true_DY_horizontal]

theorem actual_horizontal_evaluation_derivative(B:ℝ→Conn)(y:ℝ→Vec)(x:ℝ→Fin 5→Base)(u:ℝ→Fin 5→Vec)
    (i:Fin 5)(hi:∀t,u t i=horizontal (B t) (x t i) (y t))(t:ℝ):
    HasDerivAt (fun t=>angularVolume (B t) (y t) (x t) (u t)) 0 t:=by
  have E:(fun t=>angularVolume (B t) (y t) (x t) (u t))=fun _=>0:=by
    funext s
    exact actual_angularVolume_horizontal (B s) (y s) (x s) (u s) i (hi s)
  rw [E]
  exact hasDerivAt_const t 0

def angularThree(B:Conn)(a b y:Vec)(x:Fin 3→Base)(u:Fin 3→Vec):ℝ:=
    omega3 a b y (verticalPart B (x 0) y (u 0)) (verticalPart B (x 1) y (u 1))
      (verticalPart B (x 2) y (u 2))

theorem actual_angularThree_horizontal(B:Conn)(a b y:Vec)(x:Fin 3→Base)(u:Fin 3→Vec)(i:Fin 3)
    (hi:u i=horizontal B (x i) y):angularThree B a b y x u=0:=by
  unfold angularThree omega3
  fin_cases i
  · apply det6_zero_row _ (3:I)
    change verticalPart B (x 0) y (u 0)=0
    rw [hi,true_DY_horizontal]
  · apply det6_zero_row _ (4:I)
    change verticalPart B (x 1) y (u 1)=0
    rw [hi,true_DY_horizontal]
  · apply det6_zero_row _ (5:I)
    change verticalPart B (x 2) y (u 2)=0
    rw [hi,true_DY_horizontal]

theorem actual_three_horizontal_derivative(B:ℝ→Conn)(a b y:ℝ→Vec)(x:ℝ→Fin 3→Base)(u:ℝ→Fin 3→Vec)
    (i:Fin 3)(hi:∀t,u t i=horizontal (B t) (x t i) (y t))(t:ℝ):
    HasDerivAt (fun t=>angularThree (B t) (a t) (b t) (y t) (x t) (u t)) 0 t:=by
  have E:(fun t=>angularThree (B t) (a t) (b t) (y t) (x t) (u t))=fun _=>0:=by
    funext s
    exact actual_angularThree_horizontal (B s) (a s) (b s) (y s) (x s) (u s) i (hi s)
  rw [E]
  exact hasDerivAt_const t 0
#print axioms actual_horizontal_evaluation_derivative
#print axioms actual_three_horizontal_derivative
end AdS5CFT4.Gauge.KKNonAbelian
