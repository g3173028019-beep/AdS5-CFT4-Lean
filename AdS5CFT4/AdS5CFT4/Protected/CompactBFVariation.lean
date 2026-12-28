import AdS5CFT4.Protected.CompactBFRepresentative

/-! Directional variation of the actual compact representative on
arbitrary smooth local real two-form fields. The exact source/boundary
term is kept. This identifies the 5d Euler coefficients independently
of simply rearranging the ten-dimensional equation. Global Stokes with
compactly supported variations is the standard geometric input; no
global differential cohomology quantization is claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset
open scoped BigOperators

def shift(b v:RealField)(t:ℝ):RealField:=fun x I=>b x I+t*v x I
lemma actual_shift_curl(b v:RealField)(t:ℝ)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hv:∀I,DifferentiableAt ℝ (fun y=>v y I) x):
 dR (shift b v t) x=fun I=>dR b x I+t*dR v x I:=by
 funext I;unfold dR shift
 rw [mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i hi
 rw [fderiv_fun_add (hb _) ((hv _).const_mul t),fderiv_const_mul (hv _)]
 simp;ring

def slotShift(b v:RealCoeff)(t:ℝ):RealCoeff:=fun I=>b I+t*v I
lemma slot_jet(b v:RealCoeff)(I:Slot):HasDerivAt (fun t:ℝ=>slotShift b v t I) (v I) 0:=by
 unfold slotShift
 convert (((hasDerivAt_id (0:ℝ)).mul_const (v I)).const_add (b I)) using 1
 · funext t;simp
 · simp
lemma realPair_jet(a:ℝ)(p:ℕ)(b v:RealCoeff):HasDerivAt
 (fun t:ℝ=>realPair a p (slotShift b v t) (slotShift b v t)) (2*realPair a p v b) 0:=by
 unfold realPair;rw [mul_sum]
 apply HasDerivAt.fun_sum
 intro I hi
 by_cases H:I.card=p
 · simp only [H,ite_true]
   convert (((slot_jet b v I).const_mul (hScale a p*timeSign I)).mul (slot_jet b v I)) using 1
   simp [slotShift] <;>ring
 · simpa [H] using (hasDerivAt_const (0:ℝ) (0:ℝ))
lemma realWedge_jet(b v c w:RealCoeff):HasDerivAt
 (fun t:ℝ=>realWedge (slotShift b v t) (slotShift c w t)) (realWedge v c+realWedge b w) 0:=by
 unfold realWedge;rw [←sum_add_distrib]
 apply HasDerivAt.fun_sum
 intro I hi
 by_cases H:I.card=2
 · simp only [H,ite_true]
   convert (((slot_jet b v I).const_mul (sort5 I Iᶜ:ℝ)).mul (slot_jet c w Iᶜ)) using 1
   simp [slotShift] <;>ring
 · simpa [H] using (hasDerivAt_const (0:ℝ) (0:ℝ))

def variation(L G10 α gs:ℝ)(b c v w:RealField)(x:Chart):ℝ:=
 -(aB L G10 α)*realPair (aScale L x) 3 (dR v x) (dR b x)-
 aC L G10 α gs*realPair (aScale L x) 3 (dR w x) (dR c x)+
 level L G10 α gs*(realWedge (w x) (dR b x)+realWedge (c x) (dR v x))

theorem actual_rep_variation(L G10 α gs:ℝ)(b c v w:RealField)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x)
 (hv:∀I,DifferentiableAt ℝ (fun y=>v y I) x)(hw:∀I,DifferentiableAt ℝ (fun y=>w y I) x):
 HasDerivAt (fun t:ℝ=>repDensity L G10 α gs (shift b v t) (shift c w t) x) (variation L G10 α gs b c v w x) 0:=by
 have F:(fun t:ℝ=>repDensity L G10 α gs (shift b v t) (shift c w t) x)=fun t=>
   -(aB L G10 α/2)*realPair (aScale L x) 3 (slotShift (dR b x) (dR v x) t) (slotShift (dR b x) (dR v x) t)-
   (aC L G10 α gs/2)*realPair (aScale L x) 3 (slotShift (dR c x) (dR w x) t) (slotShift (dR c x) (dR w x) t)+
   level L G10 α gs*realWedge (slotShift (c x) (w x) t) (slotShift (dR b x) (dR v x) t):=by
   funext t;unfold repDensity;rw [actual_shift_curl b v t x hb hv,actual_shift_curl c w t x hc hw];rfl
 rw [F]
 have H:=(realPair_jet (aScale L x) 3 (dR b x) (dR v x)).const_mul (-(aB L G10 α/2))
 have J:=(realPair_jet (aScale L x) 3 (dR c x) (dR w x)).const_mul (aC L G10 α gs/2)
 have K:=(realWedge_jet (c x) (w x) (dR b x) (dR v x)).const_mul (level L G10 α gs)
 convert (H.sub J).add K using 1
 unfold variation;ring

def varianceBoundary(L G10 α gs:ℝ)(b c v w:RealField)(x:Chart):ℝ:=
 -(aB L G10 α)*dR (wedge4 v (starR L 3 (dR b))) x univ-
 aC L G10 α gs*dR (wedge4 w (starR L 3 (dR c))) x univ+
 level L G10 α gs*dR (wedge4 v c) x univ

theorem actual_euler_boundary(L G10 α gs:ℝ)(b c v w:RealField)(x:Chart)
 (hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x)
 (hv:∀I,DifferentiableAt ℝ (fun y=>v y I) x)(hw:∀I,DifferentiableAt ℝ (fun y=>w y I) x)
 (hSb:∀I,DifferentiableAt ℝ (fun y=>starR L 3 (dR b) y I) x)
 (hSc:∀I,DifferentiableAt ℝ (fun y=>starR L 3 (dR c) y I) x):
 variation L G10 α gs b c v w x=
 aB L G10 α*realWedge (v x) (dR (starR L 3 (dR b)) x)-level L G10 α gs*realWedge (v x) (dR c x)+
 aC L G10 α gs*realWedge (w x) (dR (starR L 3 (dR c)) x)+level L G10 α gs*realWedge (w x) (dR b x)+
 varianceBoundary L G10 α gs b c v w x:=by
 unfold variation varianceBoundary
 rw [actual_pair_wedge L (dR v) (dR b) x,actual_pair_wedge L (dR w) (dR c) x,
   actual_top_Leibniz v (starR L 3 (dR b)) x hv hSb,actual_top_Leibniz w (starR L 3 (dR c)) x hw hSc,
   actual_top_Leibniz v c x hv hc]
 ring
lemma wedge_eom_cancel(A C:ℝ)(v b c:RealCoeff)(h:∀I:Slot,I.card=3→A*b I=C*c I):A*realWedge v b=C*realWedge v c:=by
 unfold realWedge;rw [mul_sum,mul_sum];apply sum_congr rfl;intro I hi
 by_cases H:I.card=2
 · simp only [H,ite_true]
   have E:=h Iᶜ (by simp [card_compl,H]);linear_combination (sort5 I Iᶜ:ℝ)*v I*E
 · simp [H]

theorem actual_stationary_boundary(L G10 α gs:ℝ)(b c v w:RealField)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x)
 (hv:∀I,DifferentiableAt ℝ (fun y=>v y I) x)(hw:∀I,DifferentiableAt ℝ (fun y=>w y I) x)
 (hSb:∀I,DifferentiableAt ℝ (fun y=>starR L 3 (dR b) y I) x)
 (hSc:∀I,DifferentiableAt ℝ (fun y=>starR L 3 (dR c) y I) x)
 (EB:∀I:Slot,I.card=3→aB L G10 α*dR (starR L 3 (dR b)) x I=level L G10 α gs*dR c x I)
 (EC:∀I:Slot,I.card=3→aC L G10 α gs*dR (starR L 3 (dR c)) x I= -(level L G10 α gs)*dR b x I):
 HasDerivAt (fun t:ℝ=>repDensity L G10 α gs (shift b v t) (shift c w t) x) (varianceBoundary L G10 α gs b c v w x) 0:=by
 have H:=actual_rep_variation L G10 α gs b c v w x hb hc hv hw
 rw [actual_euler_boundary L G10 α gs b c v w x hc hv hw hSb hSc,
   wedge_eom_cancel _ _ (v x) _ _ EB,wedge_eom_cancel _ _ (w x) _ _ EC] at H
 convert H using 1;ring
#print axioms actual_rep_variation
#print axioms actual_euler_boundary
#print axioms actual_stationary_boundary
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
