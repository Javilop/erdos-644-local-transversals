import SevenNumbers

namespace Seven
variable {k x y z h c a p q i j o l e g h' c' a' g' e' f eG eI eF : Nat}

private theorem extra (d : Data k x y z h c a p q i j o l) :
    87*l+31*k ≤ 87*y ∧
    76*k+261*x < 87*(q+a+o+3*z+2*l+y) ∧
    (l = 0 ∨ 87*(y+q) < 87*p+14*k →
      34*k+348*x < 87*(q+a+o+4*z+3*l) ∧
      34*k+348*x < 87*(q+o+o+4*z+3*l)) := by
  obtain ⟨xy,hi,zlo,zhi,hc,xc,chi,_,_,eq,_,phi,qhi,_,_,ji,one,two,three⟩ := d
  have ll : 87*l+31*k ≤ 87*y := by omega
  have qa : 87*q+87*x < 56*k+87*l := by omega
  clear eq hc xc chi qhi
  refine ⟨ll,?_,?_⟩
  · clear three hi xy zlo zhi phi ji qa ll
    omega
  intro condition
  have low : 87*(x+q+j) ≤ 59*k := by
    clear one two three
    omega
  have sc := three.resolve_left (by omega)
  clear condition two three low hi xy zlo zhi phi qa ll
  omega

set_option maxHeartbeats 600000 in
theorem cases_of_f (d : Data k x y z h c a p q i j o l)
    (b' : FirstCount k y x z h' c' a' g' e')
    (orientG : 70*k < 87*(y+z+h)) (long : 58*k < 87*(p+o))
    (all : q+p+o+f=k) (row : Row k y q p f 0 eF x a' h' g') :
    residue k x h a < -offset k x + 6*offset k y - 3*width k x y z ∧
    Cases k (offset k x) (offset k y) (width k x y z)
      (residue k x h a) (residue k y h' a') := by
  obtain ⟨ll,sum,B⟩ := extra d
  have gg := b'.cut
  have eq := d.eq
  have qo := d.qo
  have zhi := d.zhi
  have ov' := d.ov'
  have phi := d.phi
  unfold Cases offset width residue
  constructor
  · clear long all row gg ov' phi
    by_cases zero : l = 0
    · have h1 := (B (.inl zero)).1
      clear B eq sum ll
      omega
    clear B zhi orientG
    omega
  unfold Row at row
  rcases row with r|r|r
  · left
    have h1 := (B (.inr r)).1
    clear B sum qo long all zhi gg
    by_cases zero : l = 0
    · left; omega
    right; omega
  · omega
  · right
    clear qo zhi long phi orientG
    by_cases zero : l = 0
    · left
      have h2 := (B (.inl zero)).2
      clear B sum eq ll
      omega
    right
    clear B ov'
    omega

theorem reverse_test (b : FirstCount k x y z h c a g e)
    (b' : FirstCount k y x z h' c' a' g' e')
    (av : a'+y+z ≤ k)
    (ri : Row k x h' c' e' (allowance k x y) eI y a h g)
    (cut : 87*x ≤ 34*k → 87*c'+14*k < 87*(x+h')) :
    (eI:Int) < -3*(k:Int) + 4*offset k y - 2*offset k x - 2*width k x y z +
      residue k y h' a' - residue k x h a ∨
    31*(k:Int)-4*offset k x < 2*(residue k y h' a') ∨
    (3*(k:Int) < offset k x ∧ -5*(k:Int)+3*offset k x+2*offset k y-width k x y z <
      residue k y h' a') := by
  obtain ⟨_,gg,_,_,_⟩ := b
  obtain ⟨total,_,_,cm,hc⟩ := b'
  unfold Row allowance at ri
  unfold offset width residue
  rcases ri with first|four|witness
  · right; right; grind
  · right; left; grind
  left; grind

theorem direct_test (b : FirstCount k x y z h c a g e)
    (b' : FirstCount k y x z h' c' a' g' e')
    (rg : Row k y h c e (3*k) eG x a' h' g')
    (cut : 87*c+14*k < 87*(y+h))
    (no : 2*residue k x h a ≤ 31*(k:Int)-2*offset k x-2*offset k y) :
    (eG:Int) < -3*(k:Int)+4*offset k x-2*offset k y-2*width k x y z+
      max (87*((c:Int)-x)) (residue k x h a-3*k)-residue k y h' a' := by
  obtain ⟨total,_,_,_,hc⟩ := b
  have gg := b'.cut
  unfold Row at rg
  unfold offset residue at no
  unfold offset width residue
  rcases rg with first|four|witness
  · omega
  · omega
  grind

set_option maxHeartbeats 1500000 in
theorem arithmetic (d : Data k x y z h c a p q i j o l) (t : Tight k x y z h a p o)
    (b : FirstCount k x y z h c a g e) (b' : FirstCount k y x z h' c' a' g' e')
    (av : a'+y+z ≤ k) (all : q+p+o+f=k)
    (orientG : 70*k < 87*(y+z+h) ∧ 87*c+14*k < 87*(y+h))
    (cut : 87*x ≤ 34*k → 87*c'+14*k < 87*(x+h'))
    (pi : 0 < eI) (pg : 0 < eG)
    (ri : Row k x h' c' e' (allowance k x y) eI y a h g)
    (rg : Row k y h c e (3*k) eG x a' h' g')
    (rf : Row k y q p f 0 eF x a' h' g') :
    (∃ t, Works k (87*(y:Int)) (87*(y:Int)) eG t) ∨
    (∃ t, Works k (87*(y:Int)) (87*(x:Int)) eI t) := by
  let X := offset k x
  let Y := offset k y
  let w := width k x y z
  let R := residue k x h a
  let S := residue k y h' a'
  let C := 87*((c:Int)-x)
  have hc : C ≤ R ∧ C ≤ 8*(k:Int)-2*X-Y := by
    have e1 := b.all
    have e2 := b.cmax
    unfold X Y R C residue offset
    omega
  have hr : 2*X+Y ≤ 8*(k:Int) := by
    have hi := d.hi
    unfold X Y offset
    omega
  obtain ⟨limit,cases⟩ := cases_of_f d b' orientG.1 t.long all rf
  have rev := reverse_test b b' av ri cut
  have no := no4 k X Y w R S t.range ⟨hr,t.short⟩ limit (by omega) cases
  have dir := direct_test b b' rg orientG.2 no
  have comp := compare k X Y w C R S eG eI t.range ⟨hr,t.short,t.tilt⟩
    hc limit t.alt dir rev cases
  have hy : 0 < Y ∧ Y ≤ X := by
    have hy' := t.range
    unfold X Y
    omega
  have pick := choose k X Y eG eI hy ⟨hr,t.tilt⟩ (by omega) (by omega) comp
  rw [show 31*(k:Int)+Y = 87*(y:Int) by unfold Y offset; omega,
      show 31*(k:Int)+X = 87*(x:Int) by unfold X offset; omega] at pick
  exact pick

end Seven
