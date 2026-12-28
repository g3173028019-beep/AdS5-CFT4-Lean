import AdS5CFT4.Perturbative.MHVCubeFTC

/-! # Exact four-dimensional massive-box reduction including all four pinches

Ordinary FTC on the real three-parameter cube turns the actual tangent flux
into the sum of its four face triangles. The two collapsed radial faces have
zero flux. The result is an exact m>0 identity, not an imported dimension
recurrence or a subtraction defined by solving for the desired remainder. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box
open Real Set MeasureTheory Function LongWave
open scoped Interval
set_option linter.unusedSimpArgs false

def k4 (s t m r x y : ℝ) :=J r/den s t m r x y^2
def k6 (s t m r x y : ℝ) :=J r/den s t m r x y
def I4 (s t m : ℝ) :=cube (k4 s t m)
def I6 (s t m : ℝ) :=cube (k6 s t m)
def triangleRow (s t m r q : ℝ) := (1/t)/(m+J r*s*(1-q))+(1/s)/(m+J r*t*q)
def triangleX (s t m r q : ℝ) :=(1-r)*triangleRow s t m r q
def triangleY (s t m r q : ℝ) :=r*triangleRow s t m r q
def pinches (s t m : ℝ) :=slab 1 (triangleX s t m)+slab 1 (triangleY s t m)

theorem nice_add {f g : Cubef} (F : Nice f) (G : Nice g) : Nice (fun r x y=>f r x y+g r x y):=F.add G
theorem nice_mul (k : ℝ) {f : Cubef} (F : Nice f) : Nice (fun r x y=>k*f r x y):=continuous_const.mul F
theorem perm23 {f : Cubef} (F : Nice f) : Nice (fun r y x=>f r x y):=F.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)

theorem nice_kernels {s t m : ℝ} (S : 0<s) (T : 0<t) (M : 0<m) :
    Nice (dR s t m) ∧ Nice (dX s t m) ∧ Nice (dY s t m) ∧ Nice (k4 s t m) ∧ Nice (k6 s t m) :=by
  let R (p : (ℝ×ℝ)×ℝ):=clip p.1.1;let X (p : (ℝ×ℝ)×ℝ):=clip p.1.2;let Y (p : (ℝ×ℝ)×ℝ):=clip p.2
  have cR : Continuous R:=cclip.comp continuous_fst.fst
  have cX : Continuous X:=cclip.comp continuous_fst.snd
  have cY : Continuous Y:=cclip.comp continuous_snd
  have cj : Continuous (fun p=>J (R p)):=by unfold J;fun_prop
  have cd : Continuous (fun p=>disc s t (X p) (Y p)):=by unfold disc;fun_prop
  have cD : Continuous (fun p=>den s t m (R p) (X p) (Y p)):=by unfold den;fun_prop
  have P (p : (ℝ×ℝ)×ℝ) : den s t m (R p) (X p) (Y p)≠0:=(den_pos S T M (clip_in _) (clip_in _) (clip_in _)).ne'
  have nice (f : Cubef) (C : Continuous (fun z=>f (R z) (X z) (Y z))) : Nice f:=C
  refine ⟨nice _ ?_,nice _ ?_,nice _ ?_,nice _ ?_,nice _ ?_⟩ <;>simp only [dR,dX,dY,k4,k6] <;>
    fun_prop (disch:=first | exact P | exact fun z=>pow_ne_zero _ (P z) | exact P _ | exact pow_ne_zero _ (P _) )

theorem x_faces {s t m : ℝ} (S : s≠0) (T : t≠0) (r y : ℝ) :
    fluxX s t m r 1 y-fluxX s t m r 0 y= -triangleX s t m r y :=by
  unfold fluxX triangleX triangleRow den disc A;simp only [sub_self,mul_zero,zero_add,mul_one,sub_zero,zero_mul,add_zero]
  rw [show 1/t-(1/s+1/t)= -(1/s) by ring];ring_nf
theorem y_faces {s t m : ℝ} (S : s≠0) (T : t≠0) (r x : ℝ) :
    fluxY s t m r x 1-fluxY s t m r x 0= -triangleY s t m r x :=by
  unfold fluxY triangleY triangleRow den disc A;simp only [sub_self,mul_zero,zero_add,mul_one,sub_zero,zero_mul,add_zero]
  rw [show 1/t-(1/s+1/t)= -(1/s) by ring];ring_nf

theorem box_reduction {s t m : ℝ} (S : 0<s) (T : 0<t) (M : 0<m) :
    (1+2*B s t*m)*I4 s t m=pinches s t m-B s t*I6 s t m :=by
  obtain ⟨Cr,Cx,Cy,C4,C6⟩:=nice_kernels S T M
  have jets {r x y : ℝ} (R : r∈Icc 0 1) (X : x∈Icc 0 1) (Y : y∈Icc 0 1) :=actual_jets (den_pos S T M R X Y).ne'
  have R : cube (dR s t m)=0:=by
    rw [rotate _ Cr,faceFTC (fun x y r=>fluxR s t m r x y) _ (perm23 (perm12 _ Cr)) (fun x X y Y r R=>(jets R X Y).1)]
    simp [fluxR,J]
  have X : cube (dX s t m)= -slab 1 (triangleX s t m):=by
    rw [swap23 _ Cx,faceFTC (fun r y x=>fluxX s t m r x y) _ (perm23 Cx) (fun r R y Y x X=>(jets R X Y).2.1)]
    simp [x_faces S.ne' T.ne',slab]
  have Y : cube (dY s t m)= -slab 1 (triangleY s t m):=by
    rw [faceFTC _ _ Cy (fun r R x X y Y=>(jets R X Y).2.2)]
    simp [y_faces S.ne' T.ne',slab]
  have H : cube (fun r x y=>dR s t m r x y+dX s t m r x y+dY s t m r x y)=cube (fun r x y=>
    (-(1+2*B s t*m))*k4 s t m r x y+(-B s t)*k6 s t m r x y):=by
    apply cube_congr;intro r R x X y Y
    have A:=true_divergence S.ne' T.ne' (den_pos S T M (by simpa using R) (by simpa using X) (by simpa using Y)).ne'
    simpa only [k4,k6,neg_mul,sub_eq_add_neg] using A
  rw [cube_add _ _ (nice_add Cr Cx) Cy,cube_add _ _ Cr Cx,cube_add _ _ (nice_mul _ C4) (nice_mul _ C6),cube_mul,cube_mul,R,X,Y] at H
  unfold I4 I6 pinches;linarith

end AdS5CFT4.Perturbative.FourCusp.Box
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.box_reduction
