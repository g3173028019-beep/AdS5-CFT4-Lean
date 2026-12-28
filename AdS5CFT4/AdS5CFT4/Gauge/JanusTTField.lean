import AdS5CFT4.Gauge.JanusTTNormalized
/-! Actual spatial shear of Janus pointwise normalized Einstein
difference. The scalar stress is proportional to the induced
spatial fiber metric on each of these equal-source directions. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open Real Filter Set
open scoped BigOperators Topology
def shearWeight(i:Fin 3):ℝ:=![0,1,-1] i
def sheared(A:ℝ→ℝ)(f:Field)(e t r:ℝ)(i:Fin 3):ℝ:=
  A t-log r+e*shearWeight i*f t r
def regField(f:Field):Prop:=
  ∀t r,0<r → DifferentiableAt ℝ (fun x=>f x r) t ∧ DifferentiableAt ℝ (f t) r
theorem shear_reg(A:ℝ→ℝ)(f:Field)(e:ℝ)(hA:Differentiable ℝ A)(hf:regField f)
    (t r:ℝ)(rp:0<r):reg (sheared A f e) t r:=by
  intro i
  constructor
  · exact ((hA t).sub (differentiableAt_const _)).add (((hf t r rp).1).const_mul _)
  · exact ((differentiableAt_const _).sub (differentiableAt_log rp.ne')).add (((hf t r rp).2).const_mul _)
theorem shear_part(A:ℝ→ℝ)(f:Field)(e t r:ℝ)(rp:0<r)(hA:Differentiable ℝ A)(hf:regField f)
    (a:Fin 2)(i:Fin 3):
    fpart (sheared A f e) a t r i=![deriv A t,-1/r] a+e*shearWeight i*part a f t r:=by
  fin_cases a
  · change deriv (fun x=>A x-log r+e*shearWeight i*f x r) t=_
    have H:HasDerivAt (fun x=>A x-log r+e*shearWeight i*f x r)
        (deriv A t-0+e*shearWeight i*deriv (fun x=>f x r) t) t:=
      ((hA t).hasDerivAt.sub (hasDerivAt_const t (log r))).add ((hf t r rp).1.hasDerivAt.const_mul _)
    rw [H.deriv]
    change _=deriv A t+e*shearWeight i*deriv (fun x=>f x r) t
    ring
  · change deriv (fun x=>A t-log x+e*shearWeight i*f t x) r=_
    have H:HasDerivAt (fun x=>A t-log x+e*shearWeight i*f t x)
        (0-r⁻¹+e*shearWeight i*deriv (fun x=>f t x) r) r:=
      ((hasDerivAt_const r (A t)).sub (hasDerivAt_log rp.ne')).add ((hf t r rp).2.hasDerivAt.const_mul _)
    rw [H.deriv]
    change _= -1/r+e*shearWeight i*deriv (fun x=>f t x) r
    ring
theorem shear_second(A:ℝ→ℝ)(f:Field)(e t r:ℝ)(rp:0<r)(hA:Differentiable ℝ A)(hf:regField f)
    (hAA:DifferentiableAt ℝ (deriv A) t)
    (hff:DifferentiableAt ℝ (fun x=>part 0 f x r) t ∧ DifferentiableAt ℝ (fun x=>part 1 f t x) r)
    (a:Fin 2)(i:Fin 3):
    HasDerivAt (if a=0 then fun x=>fpart (sheared A f e) a x r i
                       else fun x=>fpart (sheared A f e) a t x i)
      (![deriv (deriv A) t,1/r^2] a+e*shearWeight i*
        part a (fun t r=>part a f t r) t r) (if a=0 then t else r):=by
  fin_cases a
  · have E:(fun x=>fpart (sheared A f e) 0 x r i)=(fun x=>deriv A x+e*shearWeight i*part 0 f x r):=by
      funext x;rw [shear_part A f e x r rp hA hf];rfl
    change HasDerivAt (fun x=>fpart (sheared A f e) 0 x r i)
      (deriv (deriv A) t+e*shearWeight i*deriv (fun x=>part 0 f x r) t) t
    rw [E]
    exact hAA.hasDerivAt.add (hff.1.hasDerivAt.const_mul _)
  · have E:(fun x=>fpart (sheared A f e) 1 t x i)=ᶠ[𝓝 r](fun x=> -1/x+e*shearWeight i*part 1 f t x):=by
      filter_upwards [Ioi_mem_nhds rp] with x xp
      rw [shear_part A f e t x xp hA hf];rfl
    have J:HasDerivAt (fun x:ℝ=> -1/x) (1/r^2) r:=by
      convert ((hasDerivAt_inv rp.ne').const_mul (-1)) using 1
      · funext x;ring
      · ring
    change HasDerivAt (fun x=>fpart (sheared A f e) 1 t x i)
      (1/r^2+e*shearWeight i*deriv (fun x=>part 1 f t x) r) r
    exact (J.add (hff.2.hasDerivAt.const_mul _)).congr_of_eventuallyEq E
theorem actual_shear_difference(A:ℝ→ℝ)(f:Field)(e t r:ℝ)(rp:0<r)(hA:Differentiable ℝ A)(hf:regField f)
    (hAA:DifferentiableAt ℝ (deriv A) t)
    (hff:DifferentiableAt ℝ (fun x=>part 0 f x r) t ∧ DifferentiableAt ℝ (fun x=>part 1 f t x) r):
    let F:=sheared A f e
    fiberRicci A F t r 1/fib F t r 1-fiberRicci A F t r 2/fib F t r 2=
    -2*e*(part 0 (fun t r=>part 0 f t r) t r+4*deriv A t*part 0 f t r+
      (r^2*part 1 (fun t r=>part 1 f t r) t r-2*r*part 1 f t r)/exp (2*A t)):=by
  dsimp only
  have S(a:Fin 2)(i:Fin 3):HasDerivAt (if a=0 then fun x=>fpart (sheared A f e) a x r i
                       else fun x=>fpart (sheared A f e) a t x i)
      (![deriv (deriv A) t,1/r^2] a+e*shearWeight i*part a (fun t r=>part a f t r) t r)
      (if a=0 then t else r):=shear_second A f e t r rp hA hf hAA hff a i
  have R:reg2 (sheared A f e) t r:=by
    intro i
    exact ⟨(S 0 i).differentiableAt,(S 1 i).differentiableAt⟩
  have J(a:Fin 2)(i:Fin 3):fsecond (sheared A f e) a t r i=
      ![deriv (deriv A) t,1/r^2] a+e*shearWeight i*part a (fun t r=>part a f t r) t r:=by
    fin_cases a
    · exact (S 0 i).deriv
    · exact (S 1 i).deriv
  rw [normalized_ricci A _ t r rp (shear_reg A f e hA hf) (hA t) R,
      normalized_ricci A _ t r rp (shear_reg A f e hA hf) (hA t) R]
  simp_rw [J,shear_part A f e t r rp hA hf]
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,shearWeight,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [invForm A t r rp]
  change _=_
  simp only [invSlope,baseInv,base,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inv_one]
  field_simp [rp.ne',(exp_pos (2*A t)).ne'] <;>ring
#print axioms shear_part
#print axioms shear_second
#print axioms actual_shear_difference
end AdS5CFT4.Gauge.JanusTT
