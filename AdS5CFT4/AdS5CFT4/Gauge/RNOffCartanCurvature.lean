import AdS5CFT4.Gauge.RNOffCartanBasis
import AdS5CFT4.Gauge.SO6GaugeVariation
/-! Actual static homogeneous off-Cartan vector fluctuation A_x on the
equal three-Cartan background A_t. Curvature comes from original
potential and coordinate derivatives, including [A_t,A_x].
For one transverse direction there is no quadratic root curvature
commutator and the parity-odd F∧F uses only t,r,x slots. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffCartan
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.SO6 (Mat Ix bracket curvature)
open AdS5CFT4.Gauge.IIBLinear (EntryJet)
def connection(b s t:ℝ)(i:Ix):Mat:=if i=0 then b•J else if i=2 then mode s t else 0
def part(bd sd td:ℝ)(a i:Ix):Mat:=
  if a=1 then if i=0 then bd•J else if i=2 then mode sd td else 0 else 0
def backgroundF(bd:ℝ)(i j:Ix):Mat:=
  if i=1∧j=0 then bd•J else if i=0∧j=1 then -(bd•J) else 0
def rootF(g b s t sd td:ℝ)(i j:Ix):Mat:=
  if i=1∧j=2 then mode sd td
  else if i=2∧j=1 then -mode sd td
  else if i=0∧j=2 then (g*b)•mode (-2*t) (2*s)
  else if i=2∧j=0 then -((g*b)•mode (-2*t) (2*s))
  else 0

theorem bracket_smul_left(c:ℝ)(A B:Mat):bracket (c•A) B=c•bracket A B:=by
  simp [bracket,Matrix.smul_mul,smul_sub]
theorem bracket_smul_right(c:ℝ)(A B:Mat):bracket A (c•B)=c•bracket A B:=by
  simp [bracket,Matrix.mul_smul,smul_sub]
theorem root_comm_opp(s t:ℝ):bracket (mode s t) J= -mode (-2*t) (2*s):=by
  rw [←actual_root_charge]
  unfold bracket
  abel
theorem bracket_same(A:Mat):bracket A A=0:=by simp [bracket]
theorem bracket_zeroL(A:Mat):bracket 0 A=0:=by simp [bracket]
theorem bracket_zeroR(A:Mat):bracket A 0=0:=by simp [bracket]

theorem true_offCartan_curvature(g b bd s t sd td:ℝ)(i j:Ix):
    curvature g (connection b s t) (part bd sd td) i j=
      backgroundF bd i j+rootF g b s t sd td i j:=by
  fin_cases i <;> fin_cases j <;>
    norm_num [curvature,connection,part,backgroundF,rootF,bracket_same,bracket_zeroL,bracket_zeroR,
      bracket_smul_left,bracket_smul_right,root_comm_opp,actual_root_charge,smul_smul,smul_neg]

theorem mode_actualJet {s t:ℝ→ℝ}{sd td r:ℝ}
    (hs:HasDerivAt s sd r)(ht:HasDerivAt t td r):
    EntryJet (fun u=>mode (s u) (t u)) (mode sd td) r:=by
  have hsN:HasDerivAt (fun u=>-s u) (-sd) r:=by
    simpa only [zero_sub] using (hasDerivAt_const r (0:ℝ)).fun_sub hs
  have htN:HasDerivAt (fun u=>-t u) (-td) r:=by
    simpa only [zero_sub] using (hasDerivAt_const r (0:ℝ)).fun_sub ht
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | simpa [mode] using hs | simpa [mode] using ht | simpa [mode] using hsN | simpa [mode] using htN |
      simpa [mode] using hasDerivAt_const r (0:ℝ)

def field(b s t:ℝ→ℝ)(p:Ix→ℝ)(i:Ix):Mat:=connection (b (p 1)) (s (p 1)) (t (p 1)) i
theorem actual_coordinate_partial {b s t:ℝ→ℝ}{bd sd td:ℝ}{p:Ix→ℝ}
    (hb:HasDerivAt b bd (p 1))(hs:HasDerivAt s sd (p 1))(ht:HasDerivAt t td (p 1))
    (a i:Ix):
    EntryJet (fun u=>field b s t (Function.update p a u) i) (part bd sd td a i) (p a):=by
  by_cases h:a=1
  · subst a
    by_cases h0:i=0
    · simp only [field,Function.update_self,connection,part,h0,ite_true]
      intro k l
      simpa [Matrix.smul_apply,smul_eq_mul] using hb.mul_const (J k l)
    · by_cases h2:i=2
      · simp only [field,Function.update_self,connection,part,h0,h2,ite_true,ite_false]
        exact mode_actualJet hs ht
      · simp only [field,Function.update_self,connection,part,h0,h2,ite_true,ite_false]
        exact AdS5CFT4.Gauge.SO6.constantJet 0 (p 1)
  · simp only [field,part,h,ite_false,Function.update_of_ne (Ne.symm h)]
    exact AdS5CFT4.Gauge.SO6.constantJet _ _

theorem background_multiple(bd:ℝ)(i j:Ix):∃b:ℝ,backgroundF bd i j=b•J:=by
  unfold backgroundF
  split_ifs
  · exact ⟨bd,rfl⟩
  · exact ⟨-bd,by rw [neg_smul]⟩
  · exact ⟨0,by rw [zero_smul]⟩
theorem root_multiple(g b s t sd td:ℝ)(i j:Ix):
    ∃x y:ℝ,rootF g b s t sd td i j=mode x y:=by
  unfold rootF
  split_ifs
  · exact ⟨sd,td,rfl⟩
  · exact ⟨-sd,-td,mode_neg sd td⟩
  · exact ⟨(g*b)*(-2*t),(g*b)*(2*s),mode_smul (g*b) (-2*t) (2*s)⟩
  · rw [mode_smul,mode_neg]
    exact ⟨_,_,rfl⟩
  · exact ⟨0,0,mode_zero.symm⟩

/-- The full original internal trace and symmetric scalar source vanish
in the linearized mixed background/root product, at arbitrary pair
indices, not only a selected gauge kinetic diagonal entry. -/
theorem actual_linear_decoupling(g b bd s t sd td:ℝ)(i j k l:Ix):
    (backgroundF bd i j*rootF g b s t sd td k l).trace=0∧
    backgroundF bd i j*rootF g b s t sd td k l+
      rootF g b s t sd td k l*backgroundF bd i j=0:=by
  obtain ⟨x,X⟩:=background_multiple bd i j
  obtain ⟨y,z,Y⟩:=root_multiple g b s t sd td k l
  rw [X,Y]
  exact offroot_background_decoupling x y z
#print axioms true_offCartan_curvature
#print axioms actual_coordinate_partial
#print axioms actual_linear_decoupling
end AdS5CFT4.Gauge.RNOffCartan
