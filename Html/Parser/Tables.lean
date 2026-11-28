/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Types

namespace Html.Parser.Tables

def isSpecialHtmlTag : String → Bool
  | "address" => true
  | "applet" => true
  | "area" => true
  | "article" => true
  | "aside" => true
  | "base" => true
  | "basefont" => true
  | "bgsound" => true
  | "blockquote" => true
  | "body" => true
  | "br" => true
  | "button" => true
  | "caption" => true
  | "center" => true
  | "col" => true
  | "colgroup" => true
  | "dd" => true
  | "details" => true
  | "dir" => true
  | "div" => true
  | "dl" => true
  | "dt" => true
  | "embed" => true
  | "fieldset" => true
  | "figcaption" => true
  | "figure" => true
  | "footer" => true
  | "form" => true
  | "frame" => true
  | "frameset" => true
  | "h1" => true
  | "h2" => true
  | "h3" => true
  | "h4" => true
  | "h5" => true
  | "h6" => true
  | "head" => true
  | "header" => true
  | "hgroup" => true
  | "hr" => true
  | "html" => true
  | "iframe" => true
  | "img" => true
  | "input" => true
  | "keygen" => true
  | "li" => true
  | "link" => true
  | "listing" => true
  | "main" => true
  | "marquee" => true
  | "menu" => true
  | "meta" => true
  | "nav" => true
  | "noembed" => true
  | "noframes" => true
  | "noscript" => true
  | "object" => true
  | "ol" => true
  | "p" => true
  | "param" => true
  | "plaintext" => true
  | "pre" => true
  | "script" => true
  | "search" => true
  | "section" => true
  | "select" => true
  | "source" => true
  | "style" => true
  | "summary" => true
  | "table" => true
  | "tbody" => true
  | "td" => true
  | "template" => true
  | "textarea" => true
  | "tfoot" => true
  | "th" => true
  | "thead" => true
  | "title" => true
  | "tr" => true
  | "track" => true
  | "ul" => true
  | "wbr" => true
  | "xmp" => true
  | _ => false

def isSpecialElement (tag : String) (ns : Namespace) : Bool :=
  match ns with
  | .html => isSpecialHtmlTag tag
  | .mathml => tag == "mi" || tag == "mo" || tag == "mn" || tag == "ms" || tag == "mtext" || tag == "annotation-xml"
  | .svg => tag == "foreignObject" || tag == "desc" || tag == "title"

def isDefaultScopeBarrier (tag : String) (ns : Namespace) : Bool :=
  match ns with
  | .html =>
    tag == "applet" || tag == "caption" || tag == "html" || tag == "table" ||
    tag == "td" || tag == "th" || tag == "marquee" || tag == "object" || tag == "template"
  | .mathml => tag == "mi" || tag == "mo" || tag == "mn" || tag == "ms" || tag == "mtext" || tag == "annotation-xml"
  | .svg => tag == "foreignObject" || tag == "desc" || tag == "title"

def isImpliedEndTag : String → Bool
  | "dd" => true
  | "dt" => true
  | "li" => true
  | "optgroup" => true
  | "option" => true
  | "p" => true
  | "rb" => true
  | "rp" => true
  | "rt" => true
  | "rtc" => true
  | _ => false

def isThoroughImpliedEndTag (t : String) : Bool :=
  isImpliedEndTag t || t == "caption" || t == "colgroup" || t == "tbody" || t == "td" || t == "tfoot" || t == "th" || t == "thead" || t == "tr"

def isHeadingTag : String → Bool
  | "h1" => true
  | "h2" => true
  | "h3" => true
  | "h4" => true
  | "h5" => true
  | "h6" => true
  | _ => false

def isForeignBreakoutTag : String → Bool
  | "b" => true
  | "big" => true
  | "blockquote" => true
  | "body" => true
  | "br" => true
  | "center" => true
  | "code" => true
  | "dd" => true
  | "div" => true
  | "dl" => true
  | "dt" => true
  | "em" => true
  | "embed" => true
  | "h1" => true
  | "h2" => true
  | "h3" => true
  | "h4" => true
  | "h5" => true
  | "h6" => true
  | "head" => true
  | "hr" => true
  | "i" => true
  | "img" => true
  | "li" => true
  | "listing" => true
  | "menu" => true
  | "meta" => true
  | "nobr" => true
  | "ol" => true
  | "p" => true
  | "pre" => true
  | "ruby" => true
  | "s" => true
  | "small" => true
  | "span" => true
  | "strong" => true
  | "strike" => true
  | "sub" => true
  | "sup" => true
  | "table" => true
  | "tt" => true
  | "u" => true
  | "ul" => true
  | "var" => true
  | _ => false

def isForeignBreakoutStartTag (tag : String) (attrs : Array Attr) : Bool :=
  if isForeignBreakoutTag tag then true
  else if tag == "font" then
    attrs.any fun a => a.ns.isNone && (a.name == "color" || a.name == "face" || a.name == "size")
  else false

def adjustSvgTagName : String → String
  | "altglyph" => "altGlyph"
  | "altglyphdef" => "altGlyphDef"
  | "altglyphitem" => "altGlyphItem"
  | "animatecolor" => "animateColor"
  | "animatemotion" => "animateMotion"
  | "animatetransform" => "animateTransform"
  | "clippath" => "clipPath"
  | "feblend" => "feBlend"
  | "fecolormatrix" => "feColorMatrix"
  | "fecomponenttransfer" => "feComponentTransfer"
  | "fecomposite" => "feComposite"
  | "feconvolvematrix" => "feConvolveMatrix"
  | "fediffuselighting" => "feDiffuseLighting"
  | "fedisplacementmap" => "feDisplacementMap"
  | "fedistantlight" => "feDistantLight"
  | "feflood" => "feFlood"
  | "fefunca" => "feFuncA"
  | "fefuncb" => "feFuncB"
  | "fefuncg" => "feFuncG"
  | "fefuncr" => "feFuncR"
  | "fegaussianblur" => "feGaussianBlur"
  | "feimage" => "feImage"
  | "femerge" => "feMerge"
  | "femergenode" => "feMergeNode"
  | "femorphology" => "feMorphology"
  | "feoffset" => "feOffset"
  | "fepointlight" => "fePointLight"
  | "fespecularlighting" => "feSpecularLighting"
  | "fespotlight" => "feSpotLight"
  | "fetile" => "feTile"
  | "feturbulence" => "feTurbulence"
  | "foreignobject" => "foreignObject"
  | "glyphref" => "glyphRef"
  | "lineargradient" => "linearGradient"
  | "radialgradient" => "radialGradient"
  | "textpath" => "textPath"
  | s => s

def adjustSvgAttrName : String → String
  | "attributename" => "attributeName"
  | "attributetype" => "attributeType"
  | "basefrequency" => "baseFrequency"
  | "baseprofile" => "baseProfile"
  | "calcmode" => "calcMode"
  | "clippathunits" => "clipPathUnits"
  | "diffuseconstant" => "diffuseConstant"
  | "edgemode" => "edgeMode"
  | "filterunits" => "filterUnits"
  | "glyphref" => "glyphRef"
  | "gradienttransform" => "gradientTransform"
  | "gradientunits" => "gradientUnits"
  | "kernelmatrix" => "kernelMatrix"
  | "kernelunitlength" => "kernelUnitLength"
  | "keypoints" => "keyPoints"
  | "keysplines" => "keySplines"
  | "keytimes" => "keyTimes"
  | "lengthadjust" => "lengthAdjust"
  | "limitingconeangle" => "limitingConeAngle"
  | "markerheight" => "markerHeight"
  | "markerunits" => "markerUnits"
  | "markerwidth" => "markerWidth"
  | "maskcontentunits" => "maskContentUnits"
  | "maskunits" => "maskUnits"
  | "numoctaves" => "numOctaves"
  | "pathlength" => "pathLength"
  | "patterncontentunits" => "patternContentUnits"
  | "patterntransform" => "patternTransform"
  | "patternunits" => "patternUnits"
  | "pointsatx" => "pointsAtX"
  | "pointsaty" => "pointsAtY"
  | "pointsatz" => "pointsAtZ"
  | "preservealpha" => "preserveAlpha"
  | "preserveaspectratio" => "preserveAspectRatio"
  | "primitiveunits" => "primitiveUnits"
  | "refx" => "refX"
  | "refy" => "refY"
  | "repeatcount" => "repeatCount"
  | "repeatdur" => "repeatDur"
  | "requiredextensions" => "requiredExtensions"
  | "requiredfeatures" => "requiredFeatures"
  | "specularconstant" => "specularConstant"
  | "specularexponent" => "specularExponent"
  | "spreadmethod" => "spreadMethod"
  | "startoffset" => "startOffset"
  | "stddeviation" => "stdDeviation"
  | "stitchtiles" => "stitchTiles"
  | "surfacescale" => "surfaceScale"
  | "systemlanguage" => "systemLanguage"
  | "tablevalues" => "tableValues"
  | "targetx" => "targetX"
  | "targety" => "targetY"
  | "textlength" => "textLength"
  | "viewbox" => "viewBox"
  | "viewtarget" => "viewTarget"
  | "xchannelselector" => "xChannelSelector"
  | "ychannelselector" => "yChannelSelector"
  | "zoomandpan" => "zoomAndPan"
  | s => s

def adjustMathmlAttrs (attrs : Array Attr) : Array Attr :=
  attrs.map fun a => if a.ns.isNone && a.name == "definitionurl" then { a with name := "definitionURL" } else a

def adjustSvgAttrs (attrs : Array Attr) : Array Attr :=
  attrs.map fun a => if a.ns.isNone then { a with name := adjustSvgAttrName a.name } else a

def adjustForeignAttr (a : Attr) : Attr :=
  if a.ns.isSome then a
  else match a.name with
  | "xlink:actuate" => { a with name := "actuate", ns := some "xlink" }
  | "xlink:arcrole" => { a with name := "arcrole", ns := some "xlink" }
  | "xlink:href" => { a with name := "href", ns := some "xlink" }
  | "xlink:role" => { a with name := "role", ns := some "xlink" }
  | "xlink:show" => { a with name := "show", ns := some "xlink" }
  | "xlink:title" => { a with name := "title", ns := some "xlink" }
  | "xlink:type" => { a with name := "type", ns := some "xlink" }
  | "xml:lang" => { a with name := "lang", ns := some "xml" }
  | "xml:space" => { a with name := "space", ns := some "xml" }
  | "xmlns" => { a with name := "xmlns", ns := some "xmlns" }
  | "xmlns:xlink" => { a with name := "xlink", ns := some "xmlns" }
  | _ => a

def adjustForeignAttrs (attrs : Array Attr) : Array Attr :=
  attrs.map adjustForeignAttr

private def quirksPublicPrefixes : Array String := #[
  "+//silmaril//dtd html pro v0r11 19970101//",
  "-//as//dtd html 3.0 aswedit + extensions//",
  "-//advasoft ltd//dtd html 3.0 aswedit + extensions//",
  "-//ietf//dtd html 2.0 level 1//",
  "-//ietf//dtd html 2.0 level 2//",
  "-//ietf//dtd html 2.0 strict level 1//",
  "-//ietf//dtd html 2.0 strict level 2//",
  "-//ietf//dtd html 2.0 strict//",
  "-//ietf//dtd html 2.0//",
  "-//ietf//dtd html 2.1e//",
  "-//ietf//dtd html 3.0//",
  "-//ietf//dtd html 3.2 final//",
  "-//ietf//dtd html 3.2//",
  "-//ietf//dtd html 3//",
  "-//ietf//dtd html level 0//",
  "-//ietf//dtd html level 1//",
  "-//ietf//dtd html level 2//",
  "-//ietf//dtd html level 3//",
  "-//ietf//dtd html strict level 0//",
  "-//ietf//dtd html strict level 1//",
  "-//ietf//dtd html strict level 2//",
  "-//ietf//dtd html strict level 3//",
  "-//ietf//dtd html strict//",
  "-//ietf//dtd html//",
  "-//metrius//dtd metrius presentational//",
  "-//microsoft//dtd internet explorer 2.0 html strict//",
  "-//microsoft//dtd internet explorer 2.0 html//",
  "-//microsoft//dtd internet explorer 2.0 tables//",
  "-//microsoft//dtd internet explorer 3.0 html strict//",
  "-//microsoft//dtd internet explorer 3.0 html//",
  "-//microsoft//dtd internet explorer 3.0 tables//",
  "-//netscape comm. corp.//dtd html//",
  "-//netscape comm. corp.//dtd strict html//",
  "-//o'reilly and associates//dtd html 2.0//",
  "-//o'reilly and associates//dtd html extended 1.0//",
  "-//o'reilly and associates//dtd html extended relaxed 1.0//",
  "-//sq//dtd html 2.0 hotmetal + extensions//",
  "-//softquad software//dtd hotmetal pro 6.0::19990601::extensions to html 4.0//",
  "-//softquad//dtd hotmetal pro 4.0::19971010::extensions to html 4.0//",
  "-//spyglass//dtd html 2.0 extended//",
  "-//sun microsystems corp.//dtd hotjava html//",
  "-//sun microsystems corp.//dtd hotjava strict html//",
  "-//w3c//dtd html 3 1995-03-24//",
  "-//w3c//dtd html 3.2 draft//",
  "-//w3c//dtd html 3.2 final//",
  "-//w3c//dtd html 3.2//",
  "-//w3c//dtd html 3.2s draft//",
  "-//w3c//dtd html 4.0 frameset//",
  "-//w3c//dtd html 4.0 transitional//",
  "-//w3c//dtd html experimental 19960712//",
  "-//w3c//dtd html experimental 970421//",
  "-//w3c//dtd w3 html//",
  "-//w3o//dtd w3 html 3.0//",
  "-//webtechs//dtd mozilla html 2.0//",
  "-//webtechs//dtd mozilla html//"
]

private def quirksNoSysPrefixes : Array String := #[
  "+//silmaril//dtd html pro v0r11 19970101//",
  "-//as//dtd html 3.0 aswedit + extensions//",
  "-//advasoft ltd//dtd html 3.0 aswedit + extensions//",
  "-//ietf//dtd html 2.0 level 1//",
  "-//ietf//dtd html 2.0 level 2//",
  "-//ietf//dtd html 2.0 strict level 1//",
  "-//ietf//dtd html 2.0 strict level 2//",
  "-//ietf//dtd html 2.0 strict//",
  "-//ietf//dtd html 2.0//",
  "-//ietf//dtd html 2.1e//",
  "-//ietf//dtd html 3.0//",
  "-//ietf//dtd html 3.2 final//",
  "-//ietf//dtd html 3.2//",
  "-//ietf//dtd html 3//",
  "-//ietf//dtd html level 0//",
  "-//ietf//dtd html level 1//",
  "-//ietf//dtd html level 2//",
  "-//ietf//dtd html level 3//",
  "-//ietf//dtd html strict level 0//",
  "-//ietf//dtd html strict level 1//",
  "-//ietf//dtd html strict level 2//",
  "-//ietf//dtd html strict level 3//",
  "-//ietf//dtd html strict//",
  "-//ietf//dtd html//",
  "-//metrius//dtd metrius presentational//",
  "-//microsoft//dtd internet explorer 2.0 html strict//",
  "-//microsoft//dtd internet explorer 2.0 html//",
  "-//microsoft//dtd internet explorer 2.0 tables//",
  "-//microsoft//dtd internet explorer 3.0 html strict//",
  "-//microsoft//dtd internet explorer 3.0 html//",
  "-//microsoft//dtd internet explorer 3.0 tables//",
  "-//netscape comm. corp.//dtd html//",
  "-//netscape comm. corp.//dtd strict html//",
  "-//o'reilly and associates//dtd html 2.0//",
  "-//o'reilly and associates//dtd html extended 1.0//",
  "-//o'reilly and associates//dtd html extended relaxed 1.0//",
  "-//sq//dtd html 2.0 hotmetal + extensions//",
  "-//softquad software//dtd hotmetal pro 6.0::19990601::extensions to html 4.0//",
  "-//softquad//dtd hotmetal pro 4.0::19971010::extensions to html 4.0//",
  "-//spyglass//dtd html 2.0 extended//",
  "-//sun microsystems corp.//dtd hotjava html//",
  "-//sun microsystems corp.//dtd hotjava strict html//",
  "-//w3c//dtd html 3 1995-03-24//",
  "-//w3c//dtd html 3.2 draft//",
  "-//w3c//dtd html 3.2 final//",
  "-//w3c//dtd html 3.2//",
  "-//w3c//dtd html 3.2s draft//",
  "-//w3c//dtd html 4.0 frameset//",
  "-//w3c//dtd html 4.0 transitional//",
  "-//w3c//dtd html experimental 19960712//",
  "-//w3c//dtd html experimental 970421//",
  "-//w3c//dtd w3 html//",
  "-//w3o//dtd w3 html 3.0//",
  "-//webtechs//dtd mozilla html 2.0//",
  "-//webtechs//dtd mozilla html//",
  "-//w3c//dtd html 4.01 frameset//",
  "-//w3c//dtd html 4.01 transitional//"
]

private def quirksPublicExact : Array String := #[
  "-//w3o//dtd w3 html strict 3.0//en//",
  "-/w3c/dtd html 4.0 transitional/en",
  "html"
]

private def limitedPublicPrefixes : Array String := #[
  "-//w3c//dtd xhtml 1.0 frameset//",
  "-//w3c//dtd xhtml 1.0 transitional//"
]

private def limitedWithSysPrefixes : Array String := #[
  "-//w3c//dtd xhtml 1.0 frameset//",
  "-//w3c//dtd xhtml 1.0 transitional//",
  "-//w3c//dtd html 4.01 frameset//",
  "-//w3c//dtd html 4.01 transitional//"
]

def computeQuirksMode (dt : DocType) : QuirksMode :=
  if dt.forceQuirks || dt.name != some "html" then .quirks
  else
    let pub := (dt.publicId.getD "").toLower
    let sys := (dt.systemId.getD "").toLower
    if dt.systemId.isSome && sys == "http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd" then .quirks
    else if dt.publicId.isSome &&
      (quirksPublicExact.any (fun p => pub == p) ||
       quirksPublicPrefixes.any (fun p => pub.startsWith p) ||
       (dt.systemId.isNone && quirksNoSysPrefixes.any (fun p => pub.startsWith p))) then .quirks
    else if dt.publicId.isSome &&
      (limitedPublicPrefixes.any (fun p => pub.startsWith p) ||
       (dt.systemId.isSome && limitedWithSysPrefixes.any (fun p => pub.startsWith p))) then .limitedQuirks
    else .noQuirks

end Html.Parser.Tables
