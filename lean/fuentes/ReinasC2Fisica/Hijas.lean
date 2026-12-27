import ReinasC2Mixtas

/-! Artículo 6, A2a. El margen de la rama reequilibrada anula
los potenciales de línea en ambos extremos de una respuesta. -/
namespace ReinasC2Fisica.Hijas
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasC2Respuesta ReinasC2Catalogo ReinasC2Filas
open ReinasC2Cierre.Inserciones (ordinarios primera ramaHija)
open Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- Se fija una fila x y una columna y entre las supervivientes. -/
def potencial (R C : Finset ℕ) (x y : ℕ) (g : At → ℂ) (l : ℕ) : ℂ :=
  if l ∈ R then g {l,y} else if l ∈ C then g {x,l} - g {x,y} else g {l}

def centra (L R C : Finset ℕ) (x y : ℕ) (g : At → ℂ) (e : At) : ℂ :=
  g e - ∑ l ∈ L, if l ∈ e then potencial R C x y g l else 0

def retirado (L R C : Finset ℕ) (x y : ℕ) (e : At) : Prop :=
  (∃ l ∈ L, l ∉ R ∧ l ∉ C ∧ e = {l}) ∨
  (∃ i ∈ R, e = {i,y}) ∨ (∃ j ∈ C, e = {x,j})

def soporteLibre (n : ℕ) (D L R C : Finset ℕ) (x y : ℕ) :=
  (activos n D L).filter (fun e => ¬retirado L R C x y e)

include Y in
theorem parCentrado {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C)
    (x y : ℕ) (g : At → ℂ) :
    centra L R C x y g {i,j} = g {i,j} - (g {i,y} + (g {x,j} - g {x,y})) := by
  have hji : j ∉ R := fun h => disjoint_left.mp Y.H.separa h hj
  have hne : i ≠ j := fun he => hji (he ▸ hi)
  have hsub : ({i,j} : At) ⊆ L := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact h.symm ▸ Y.H.filas hi
    exact (mem_singleton.mp h).symm ▸ Y.H.cols hj
  rw [centra,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,
    sum_insert (by simp [hne]),sum_singleton]
  simp [potencial,hi,hji,hj]

include Y in
theorem anula {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C)
    (g : At → ℂ) {e : At} (he : retirado L R C x y e) :
    centra L R C x y g e = 0 := by
  rcases he with ⟨l,hl,hr,hc,rfl⟩|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
  · simp [centra,potencial,hr,hc,hl]
  · rw [parCentrado Y hi hy]
    ring
  · rw [parCentrado Y hx hj]
    ring

theorem quitaLineas (k : ℕ) (g : At → ℂ) (u : ℕ → ℂ) :
    (∑ e ∈ activos n D L, amplitud Y k e *
      (g e - ∑ l ∈ L, if l ∈ e then u l else 0)) =
      ∑ e ∈ activos n D L, amplitud Y k e * g e := by
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sub_eq_self,sum_comm]
  refine sum_eq_zero fun l hl => ?_
  have hm := congrArg (fun a : ℂ => a * u l) (Compresion.margen Y l hl k)
  simpa [sum_mul,ite_mul,mul_ite] using hm

theorem quita (k : ℕ) {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) (g : At → ℂ) :
    (∑ e ∈ activos n D L, amplitud Y k e * g e) =
    ∑ e ∈ soporteLibre n D L R C x y, amplitud Y k e * centra L R C x y g e := by
  rw [← quitaLineas Y k g (potencial R C x y g),soporteLibre,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  change amplitud Y k e * centra L R C x y g e = _
  by_cases h : retirado L R C x y e
  · rw [if_neg (not_not.mpr h),anula Y hx hy g h,mul_zero]
  rw [if_pos h]

def dos (n : ℕ) (D L R C : Finset ℕ) (x y : ℕ)
    (u v : At → ℂ) (G : At → At → ℂ) : ℂ :=
  let S := soporteLibre n D L R C x y
  ∑ z ∈ S, v z * ∑ e ∈ S, u e *
    centra L R C x y (fun a => centra L R C x y (G a) z) e

theorem dosIgual {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) (k i : ℕ) (G : At → At → ℂ) :
    Red.proyecta Y k i G =
      dos n D L R C x y (amplitud Y k) (amplitud Y i) G := by
  unfold Red.proyecta
  simp only [← mul_sum]
  simp_rw [fun e => quita Y i hx hy (G e)]
  simp only [mul_sum]
  rw [sum_comm]
  unfold dos
  refine sum_congr rfl fun z _ => ?_
  rw [← quita Y k hx hy (fun a => centra L R C x y (G a) z),mul_sum]
  exact sum_congr rfl fun e _ => mul_left_comm _ _ _

def recorte (x y : ℕ) (G : At → At → Dos) (H : Red.Doble) (a g : ℕ) : ℂ :=
  Triangulo.mitad a (fun k => (((a-k-1:ℕ):ℂ)+1)⁻¹) (fun k i =>
    dos n D L R C x y (amplitud Y k) (amplitud Y i)
      (fun e z => lee (G e z) (a-k-1-i) g - H e z (a-k-1-i) g))

theorem recorta {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) (G : At → At → Dos)
    (F : ℕ → Aux) (H : Red.Doble) (a g : ℕ)
    (hf : ∀ k i, Red.proyecta Y k i (fun e z => lee (G e z) 0 g) =
      Compresion.valor Y F k i g) :
    Triangulo.resto Y G F H a g = recorte Y x y G H a g := by
  have he : Triangulo.lectura Y G F H a g = Triangulo.dato Y G H a g := by
    funext k i
    unfold Triangulo.lectura
    split
    · rename_i h
      rw [← Choques.reduce,← hf,Triangulo.dato,h]
      simp only [Red.proyecta,mul_sub,sum_sub_distrib]
    · rfl
  rw [Triangulo.resto,he,recorte]
  unfold Triangulo.dato
  simp_rw [dosIgual Y hx hy]

theorem ordinario {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) (a g : ℕ) :
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (ordinarios Y a g) a g =
      recorte Y x y (Pares.ordinaria Y) (ordinarios Y a g) a g :=
  recorta Y hx hy _ _ _ a g (fun k i => Compresion.fuenteU Y k i g)

theorem marcado {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) (a g : ℕ) :
    Triangulo.resto Y (Pares.marcada Y) Compresion.marcaNormal (Red.podadoV Y a g) a g =
      recorte Y x y (Pares.marcada Y) (Red.podadoV Y a g) a g :=
  recorta Y hx hy _ _ _ a g (fun k i => Compresion.fuenteV Y k i g)

def hojas (x y : ℕ) : Prop :=
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → recorte Y x y (Pares.ordinaria Y) (ordinarios Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → recorte Y x y (Pares.marcada Y) (Red.podadoV Y a g) a g = 0)

def condicion : Prop :=
    (1 < ordenInsercion J n → primera Y (gradoAux (ordenInsercion J n) J)) ∧
    ∃ x ∈ R, ∃ y ∈ C, hojas Y x y

theorem conPivotes {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) :
    ramaHija Y ↔
      (1 < ordenInsercion J n → primera Y (gradoAux (ordenInsercion J n) J)) ∧ hojas Y x y := by
  unfold ramaHija hojas
  simp only [ordinario Y hx hy,marcado Y hx hy]

theorem hijaIff : ramaHija Y ↔ condicion Y := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by rw [Y.H.nr];exact Y.hs)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < C.card by rw [Y.H.nc];exact Y.hs)
    exact ⟨h.1,x,hx,y,hy,((conPivotes Y hx hy).mp h).2⟩
  · rintro ⟨h,x,hx,y,hy,hh⟩
    exact (conPivotes Y hx hy).mpr ⟨h,hh⟩

section Fisica

open ReinasC2Cierre.Inserciones (variacion)
variable {m : ℕ}
    (X : DatosRama n s J p b B K r D L R C (ReinasRefina.via n m D))

/-- Factor de reequilibrio de la hija en el átomo superviviente. -/
def giro (e : At) (z : ℂ) := Complex.exp (∑ l ∈ e, X.v l z)

def respuesta (k : ℕ) (e : At) :=
  ((k:ℂ)+1) * (((2*r:ℝ):ℂ)^(k+1) *
    (ReinasRefina.via n m D e 0 * jet (giro X e) (k+1) +
      variacion n m D e * jet (giro X e) k))

theorem amplitudFisica (k : ℕ) (e : At) (he : e ∈ activos n D L) :
    amplitud X k e = respuesta X k e := by
  have hsub : e ⊆ L := (mem_filter.mp he).2
  have hg : AnalyticAt ℂ (giro X e) 0 := by
    have hh : AnalyticAt ℂ (fun z => ∑ i ∈ e, X.v i z) 0 :=
      Finset.analyticAt_sum (f:=X.v) e (fun i hi => X.hv i (hsub hi))
    exact hh.cexp
  let c := ReinasRefina.via n m D e 0
  let u := variacion n m D e
  have hx : X.x e = fun z => c * giro X e z + z * (u * giro X e z) := by
    funext z
    rw [X.hcal e he z]
    simp only [giro,c,u,variacion,ReinasRefina.via,recorrido]
    ring
  have ha : AnalyticAt ℂ (fun z => c * giro X e z) 0 := analyticAt_const.mul hg
  have hb : AnalyticAt ℂ (fun z => u * giro X e z) 0 := analyticAt_const.mul hg
  have hc : AnalyticAt ℂ (fun z => z * (u * giro X e z)) 0 := analyticAt_id.mul hb
  rw [amplitud,activa he,escalon,hx,jetSuma ha hc,jetZ hb,jetEscala c hg,jetEscala u hg]
  rfl

theorem sitio (k : ℕ) (e : At) (he : e ∈ activos n D L)
    (hs : e.card = 4) :
    amplitud X k e =
    ((k:ℂ)+1) * (((2*r:ℝ):ℂ)^(k+1) *
      (ReinasRefina.via n m D e 1 * jet (giro X e) k)) := by
  have hp : ¬parOrigen (ReinasCorrespondencia.filas n D)
      (ReinasCorrespondencia.columnas n D) e := by
    rintro ⟨i,hi,l,hl,rfl⟩
    have hne : i ≠ l := fun h =>
      disjoint_left.mp (ReinasCorrespondencia.separacion n D) hi (h.symm ▸ hl)
    simp [hne] at hs
  have hv : ¬vacOrigen (ReinasCorrespondencia.filas n D)
      (ReinasCorrespondencia.columnas n D) e := by
    rintro ⟨i,_,_,rfl⟩
    simp at hs
  have h0 : ReinasRefina.via n m D e 0 = 0 := by
    simp [ReinasRefina.via,recorrido,precioOrigen,hp,hv]
  rw [amplitudFisica X k e he,respuesta,variacion,h0]
  ring

theorem recorteFisico (x y : ℕ) (G : At → At → Dos) (H : Red.Doble) (a g : ℕ) :
    recorte X x y G H a g =
      Triangulo.mitad a (fun k => (((a-k-1:ℕ):ℂ)+1)⁻¹) (fun k i =>
        dos n D L R C x y (respuesta X k) (respuesta X i)
          (fun e z => lee (G e z) (a-k-1-i) g - H e z (a-k-1-i) g)) := by
  have he (k i : ℕ) (f : At → At → ℂ) :
      dos n D L R C x y (amplitud X k) (amplitud X i) f =
      dos n D L R C x y (respuesta X k) (respuesta X i) f := by
    unfold dos
    refine sum_congr rfl fun z hz => ?_
    rw [amplitudFisica X i z (mem_filter.mp hz).1]
    congr 1
    exact sum_congr rfl fun e he => by rw [amplitudFisica X k e (mem_filter.mp he).1]
  unfold recorte
  simp_rw [he]

end Fisica

end
end ReinasC2Fisica.Hijas
