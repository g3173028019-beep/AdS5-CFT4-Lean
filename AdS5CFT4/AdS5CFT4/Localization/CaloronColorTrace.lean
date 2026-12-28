import AdS5CFT4.Localization.CaloronAffineCurvature
import AdS5CFT4.Localization.CaloronReducedCurvature
/-! Actual two-color embedding of each constituent at arbitrary
finite rank: literal matrix units and trace products give the
same reduced curvature contraction. The affine twist preserves
both full-trace action and topological density because it is
a genuine multiplicative trace-preserving color automorphism. -/
noncomputable section
open Real Complex Finset Matrix
namespace AdS5CFT4.Localization.Caloron
variable {n:ℕ}

def color(i j:colors n)(v:V3):CMat n:=
  Matrix.single i i ((v 2:ℂ)/2)+Matrix.single j j (-(v 2:ℂ)/2)+
  Matrix.single i j (((v 0:ℂ)-I*(v 1:ℂ))/2)+
  Matrix.single j i (((v 0:ℂ)+I*(v 1:ℂ))/2)

theorem actual_color_trace(i j:colors n)(H:i≠j)(v w:V3):
    ((color i j v)*(color i j w)).trace=((dot v w:ℝ):ℂ)/2:=by
  simp only [color,add_mul,mul_add,Matrix.trace_add,Matrix.trace_single_mul,
    Matrix.single_apply]
  simp only [H,Ne.symm H,false_and,and_false,true_and,and_true,ite_true,ite_false,
    mul_zero,zero_mul,add_zero,zero_add]
  unfold dot
  push_cast
  simp only [Fin.sum_univ_succ,Fin.isValue,Fin.succ_zero_eq_one,Fin.val_succ]
  ring_nf
  simp [Complex.I_sq]
  ring

abbrev Curv(n:ℕ):=Fin 4→Fin 4→CMat n
def embeddedF(i j:colors n)(e b:Fin 3→V3):Curv n:=
  fun u v=>color i j (fun a=>field (e a) (b a) u v)
def traceAction(g:ℝ)(F:Curv n):ℝ:=
  (∑u:Fin 4,∑v:Fin 4,(Matrix.trace (F u v*F u v)).re)/(2*g)
def traceCharge(F:Curv n):ℝ:=
  ((Matrix.trace (F 0 1*F 2 3)).re-(Matrix.trace (F 0 2*F 1 3)).re+
    (Matrix.trace (F 0 3*F 1 2)).re)/(4*π^2)

theorem embedded_action(i j:colors n)(H:i≠j)(g:ℝ)(e b:Fin 3→V3):
    traceAction g (embeddedF i j e b)=actionDensity g e b:=by
  unfold traceAction embeddedF actionDensity contract
  simp_rw [actual_color_trace i j H]
  norm_num [dot,pow_two,Complex.div_re,Fin.sum_univ_succ]
  ring

theorem embedded_charge(i j:colors n)(H:i≠j)(e b:Fin 3→V3):
    traceCharge (embeddedF i j e b)=pontryaginDensity e b:=by
  unfold traceCharge embeddedF pontryaginDensity wedgeSquare
  simp_rw [actual_color_trace i j H]
  norm_num [dot,Complex.div_re,Fin.sum_univ_succ]
  ring

def twistedF(L:ℝ)(d:colors n→ℤ)(t:ℝ)(F:Curv n):Curv n:=fun u v=>twist L d t (F u v)

theorem invariant_product(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A B:CMat n):
    (Matrix.trace (twist L d t A*twist L d t B))=Matrix.trace (A*B):=by
  rw [←twist_mul,twist_trace]

theorem invariant_action(L:ℝ)(d:colors n→ℤ)(t g:ℝ)(F:Curv n):
    traceAction g (twistedF L d t F)=traceAction g F:=by
  simp only [traceAction,twistedF,invariant_product]
theorem invariant_charge(L:ℝ)(d:colors n→ℤ)(t:ℝ)(F:Curv n):
    traceCharge (twistedF L d t F)=traceCharge F:=by
  simp only [traceCharge,twistedF,invariant_product]

#print axioms actual_color_trace
#print axioms embedded_action
#print axioms embedded_charge
#print axioms invariant_action
#print axioms invariant_charge
end AdS5CFT4.Localization.Caloron
