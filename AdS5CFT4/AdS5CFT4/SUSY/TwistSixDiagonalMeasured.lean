import AdS5CFT4.SUSY.TwistSixTreeDescendants

/-! # Independent diagonal 2222 tree data after removing twist-four ancestors
Show the first descendant coefficient is that of the true *sum* of the
two-variable four-dimensional tree waves. Subtract it from the s=6
2222 local Mellin row and decompose what remains in the pure twist-six
primary tower. Only the GFF Gram norms and the two true tree rows are
needed for the 2222 unitarity square, not the 3333 eigenvalue input. -/
open Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedTree
open MixedRow MixedSix MixedDesc TwistFour Hahn OneLoopLC PositiveBlock

def treeWeight (i:ℕ):=disconnected (2*i)*gammaSG (2*i)/2
def treeFull (x y:ℝ)(i:ℕ):=treeWeight i*realWave ((2*i:ℕ)+4:ℝ) 3 x y/(x*y)^4

theorem physical_tree {x y:ℝ}(p:0<x)(h:x<1)(q:0<y)(s:y<1):
    HasSum (treeFull x y) (detOf tc x y):=by
  have R {t:ℝ}(a:0<t)(b:t<1):HasSum (fun i:ℕ↦treeWeight i*spin (2*i) t) (tc t):=by
    simpa [treeWeight,tc] using all_spin (V:=1-t) (by linarith) (by linarith)
  have X:=((R p h).mul_left x).mul_right (f y);have Y:=((R q s).mul_left y).mul_right (f x)
  apply ((X.sub Y).div_const (x-y)).congr_fun;intro i
  rw [f_agree q.le s,f_agree p.le h];unfold treeFull realWave spin
  have K(t:ℝ):t^((2*i:ℕ)+4:ℝ)=t^(2*i)*t^4:=by
    rw [show ((2*i:ℕ):ℝ)+4=((2*i+4:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,pow_add]
  rw [K x,K y,show y^(3:ℝ)=y^3 from Real.rpow_natCast y 3,show x^(3:ℝ)=x^3 from Real.rpow_natCast x 3]
  field_simp [p.ne',q.ne'] <;>ring

theorem ancestor_limit {z:ℝ}(p:0<z)(h:z<1):
    Tendsto (fun y↦((∑'i,treeFull (X (1-z) y) y i)-tc z)/(y*X (1-z) y))
      (𝓝[>] 0) (𝓝 (-(mc z)/3)):=by
  apply (real_ancestor p h).congr'
  filter_upwards [range' (sub_pos.mpr h) (by linarith:1-z<1),self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with y R Y
  rw [(physical_tree R.1 R.2.1 Y (R.2.2.trans R.2.1)).tsum_eq]

def diagonal (l:ℕ):ℝ:= -6*common l
theorem first_diagonal {V:ℝ}(v:0<V)(h:V<1):
    HasSum (fun i:ℕ↦diagonal (2*i)*MixedRow.block (2*i) (1-V))
      ((original V).re- (-(mc (1-V))/3)):=by
  have C:original V=(-2/3:ℂ)*MixedRow.row V:=matching_integrals V
  have R:(original V).re= -(2/3)*(MixedRow.row V).re:=by rw [C];simp [Complex.mul_re];ring
  rw [R,mc,sub_sub_cancel]
  have S:=(physical_projection v h.le).mul_left (-1/3:ℝ)
  convert S.congr_fun (g:=fun i:ℕ↦diagonal (2*i)*MixedRow.block (2*i) (1-V)) (fun i↦by unfold diagonal unitMixed;ring) using 1
  ring

theorem both_in_source_units (l:ℕ):
    (4*(2*2):ℝ)*diagonal l=common l*m22 ∧ (4*(2*3):ℝ)*unitMixed l=common l*m23:=
  ⟨by unfold diagonal m22;ring,source_units l⟩

/-- No 3333 tree coefficient or previously solved eigenvalue is used:
the only dynamical inputs in this projected moment are the two measured
tree rows above. Two independent GFF channel norms are still required. -/
theorem two_inputs {l:ℕ}(u v p q x y:ℝ)
    (hA:u^2+v^2=a2 l)(hB:p^2+q^2=a3 l)(orth:u*p+v*q=0)
    (t2:u^2*x+v^2*y=m22)(t3:u*p*x+v*q*y=m23):
    u^2*x^2+v^2*y^2=m22^2/a2 l+m23^2/a3 l:=by
  have rel:u*p*(x-y)=m23:=by linear_combination t3-y*orth
  have det:(u*p)^2=(v*q)^2:=by linear_combination (u*p-v*q)*orth
  field_simp [(p2 l).ne',(p3 l).ne'];rw [←hA,←hB,←t2,←rel];linear_combination -u^2*(x-y)^2*det

#print axioms ancestor_limit
#print axioms first_diagonal
#print axioms two_inputs
end AdS5CFT4.SUSY.MixedTree
